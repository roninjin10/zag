"""Scope of a pinned library compilation, including files with no AIR.

A list of compiled declarations is not a list of all Zig source. Keep the
Git population and the compiler population separately reconstructible.
"""
from collections import defaultdict
import subprocess

from .access_graph import reachable
from .air import digest
from .air_check import encoded
from .capture import require


def sources(project, revision):
    result = {}
    raw = subprocess.check_output(["git", "ls-tree", "-r", "-z", revision], cwd=project)
    for line in raw.split(b"\0"):
        if not line.endswith(b".zig"):
            continue
        meta, name = line.split(b"\t", 1)
        mode, kind, blob = meta.decode().split()
        path = name.decode()
        require(kind == "blob" and path not in result, "unexpected tracked Zig file")
        result[path] = dict(mode=mode, blob=blob, bodies=[])
    require(result, "missing Git source inventory")
    return result


def measure(bodies, data, roots):
    graph = data["records"]
    keys = reachable(bodies, roots)
    unresolved = direct = checked = early = admitted = 0
    for k in keys:
        row = graph[k]
        if "open" not in row:
            admitted += 1
            checked += len(row["calls"])
        else:
            early += len(row.get("prefix", {}).get("calls", ()))
        for _, dst in row["calls"]:
            if dst in bodies:
                direct += 1
            else:
                unresolved += 1
    return dict(bodies=len(keys), admitted=admitted, projectBodies=sum(bodies[k].source_bound for k in keys),
                resolvedSites=direct, admittedSites=checked, prefixSites=early,
                openSites=direct-checked-early, unresolvedSites=unresolved)


def callers(bodies, data):
    """Reverse all known incoming edges into project code, including open suffixes."""
    targets = {k: dict(body=[], prefix=[], open=[]) for k, b in bodies.items() if b.source_bound}
    counts = dict(body=0, prefix=0, open=0)
    for k, b in sorted(bodies.items()):
        row = data["records"][k]
        early = dict(row.get("prefix", {}).get("calls", ()))
        for e in b.calls:
            if e.target not in targets:
                continue
            mode = ("body" if "open" not in row else
                    "prefix" if early.get(e.pc) == e.target else "open")
            targets[e.target][mode].append((k, e.pc))
            counts[mode] += 1
    return dict(targets=targets, counts=counts,
                withoutKnownCallers=sum(not any(groups.values()) for groups in targets.values()),
                boundary="Every resolved call to source-bound code is indexed by target, caller and instruction. "
                         "Body and prefix denote conditional access checks only. Absent or unknown incoming "
                         "calls cannot establish a caller contract. All unresolved targets remain open.")


def inventory(project, revision, bodies, data):
    files = sources(project, revision)
    for k, b in sorted(bodies.items()):
        if b.source_bound:
            key = "src/" + b.source
            require(key in files and files[key]["mode"] in ("100644", "100755"), "untracked AIR source")
            files[key]["bodies"].append(k)
    by_tree = defaultdict(lambda: dict(files=0, withBodies=0, bodies=0))
    for path, row in files.items():
        node = by_tree[path.split("/")[0] if "/" in path else "."]
        node["files"] += 1
        node["withBodies"] += bool(row["bodies"])
        node["bodies"] += len(row["bodies"])
    exports = {r["id"] for r in data["entries"].values()}
    stored = {s["target"] for s in data.get("functionStores", ()) if s["target"] in bodies}
    methods = {s["target"] for s in data.get("methodArguments", ()) if s["target"] in bodies}
    starts = stored | methods
    with_air = sum(bool(row["bodies"]) for row in files.values())
    result = dict(revision=revision, files=files, byTree=dict(by_tree), tracked=len(files),
                incoming=callers(bodies, data),
                withBodies=with_air, withoutBodies=len(files)-with_air,
                storedTargets=sorted(stored), additionalStarts=sorted(starts - reachable(bodies, exports)),
                possibleClosure=measure(bodies, data, exports | starts), inventorySha256=digest(encoded(files)),
                boundary="A file is counted once when at least one AIR body matches its path and bytes. "
                         "This proves no coverage of other declarations or configurations. The expanded "
                         "graph starts at exports and every captured stored function with a body. "
                         "It is neither a reachability proof nor a complete set of indirect targets. "
                         "No additional start receives host permissions.")
    if "methodArguments" in data:
        result["methodTargets"] = sorted(methods)
        result["boundary"] += (" The expanded graph also includes the captured members of immutable "
                               "table arguments for which the target body is available.")
    return result


# This binds the host's ABI spelling. It never supplies a grant to solve().
METHODS = (
    (3, "destroy", "evmcDestroy", 1, False),
    (4, "execute", "evmcExecute", 7, False),
    (5, "get_capabilities", "evmcGetCapabilities", 1, False),
    (6, "set_option", "evmcSetOption", 3, True),
)


def evmc_methods(host, data, bodies):
    factory, wrapper = "evmc_create_guillotine", "evmc_create_guillotine_evmc"
    ctor, alias = (data["entries"][name]["id"] for name in (factory, wrapper))
    policies = {r["name"]: r["requires"] for r in host["entries"] if r["name"] in (factory, wrapper)}
    require(policies[factory] == policies[wrapper] and policies[factory], "different EVMC factory contracts")
    table = data.get("returnedTables", {}).get(ctor)
    forwards = data.get("tableAliases", {}).get(alias, {}).get("callee") == ctor
    methods = {}
    for slot, field, name, arity, optional in METHODS:
        expected = "evmc_c_api." + name
        item = methods[field] = dict(slot=slot, optional=optional, expected=expected,
                                     status="open installation", dispatch="open", permissions={})
        if not table or slot not in table["slots"]:
            continue
        info = table["slots"][slot]
        k = info["target"]
        body = bodies.get(k)
        if not body:
            continue
        require(body.source_bound and body.name.rpartition("#")[0] == expected and
                body.source == "evmc_c_api.zig" and body.sha == host["sources"][body.source] and
                len(body.params) == arity and body.params[0] == table["receiver"] and
                info["optional"] is optional and body.convention == "aarch64_aapcs_darwin",
                f"wrong EVMC method at field {slot}")
        item.update(id=k, record=body.record, store=info["store"], signature=info["signature"],
                    installation=f"Install{ctor}Field{slot}To{k}", status="conditional installation")
        if k in data["receiverReturns"]:
            proof = data["receiverReturns"][k]
            item.update(bodyProof=proof["claim"], value=proof["value"], status="total AIR body after valid entry")
        elif "open" in data["records"][k]:
            item["bodyOpen"] = data["records"][k]["open"]
    return dict(factory=ctor, alias=alias, aliasForwards=forwards, methods=methods,
                hostContracts=policies, hostManifest=host["manifest"],
                receiverLifetime="open", allocation="open", releaseCallbacks="open",
                boundary="The factory and its alias retain their own caller obligations. Each named method "
                         "must match a pinned declaration and slot. The proof begins on the live success "
                         "path. It says nothing about earlier allocation, retention, later mutation, "
                         "dispatch by the host or validity of any subsequent receiver.")



def audit(data, bodies, scope):
    require(scope and bodies, "project coverage requires the original source and host policy")
    project, host, target = scope
    expected = inventory(project, host["revision"], bodies, data)
    require(encoded(data.get("projectInventory")) == encoded(expected), "changed Git source inventory")
    if target == "evmc":
        require(encoded(data.get("evmcMethods")) == encoded(evmc_methods(host, data, bodies)),
                "changed EVMC methods")
    else:
        require("evmcMethods" not in data, "unexpected EVMC methods")
