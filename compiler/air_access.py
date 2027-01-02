"""Check typed memory accesses across one resolved Zig compilation."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import json
import subprocess
import tempfile
import zlib

from . import (access_allocation, access_argument, access_callback, access_capture, access_context, access_control, access_fill, access_frame, access_growth,
               access_issuer, access_loan, access_parent, access_project, access_relay, access_request, access_result,
               access_route, access_scalar, access_search,
               access_text, access_total, air_host, call_closure)
from .access_body import analyze, READ, WRITE, STORE, counted
from .access_evidence import metadata, postcondition, prefix_record, spans
from .access_graph import solve, prefixes, scope_counts
from .air_graph import _object
from .air import digest
from .air_check import encoded
from .capture import require, Unsupported

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {"shared": {"evm_c_api.zig", "evm_c_api_chains.zig"}, "evmc": {"evmc_c_api.zig"}}


def boundary(constructed, tagged=False, text=False, immediate=False):
    summaries = "scalar, initialized aggregate or formal-origin" if constructed else "scalar or formal-origin"
    if tagged:
        summaries += " or tagged"
    if text:
        summaries += " or static NUL-terminated text"
    termination = "Termination is open except for immediate returns." if immediate else "Termination is open."
    return [
        "Typed-access results are conditional on valid initialized entry objects for reads, writable objects "
        "for stores, separation from writers, and live ordinary memory without outside interference.",
        "A read is of a live initialized typed object, including only active fields. Active union tags and "
        "by-value argument validity are premises. An update requires initialized exclusive storage.",
        "An optional region is required only when present. Slice permissions cover the full span. "
        "For counted pointers the extent is in elements and must fit the address space. "
        "Starting by-value arguments must be defined, including their active fields.",
        "Stack slots are fresh and live throughout their lexical region and nested ordinary calls. "
        "Stack capacity is sufficient. Scalar and register evaluations "
        f"are assumed defined. Only recorded {summaries} return summaries are available. {termination}",
        "All records must be from one trusted compilation. sourceBound checks the named file only, "
        "not imports, code generation, or build options.",
        "Only the explicit operations supported by this projection are covered. Generation, record completeness, "
        "Zig type and field semantics, SSA dominance, structural analysis and ABI lowering are trusted.",
        "The kernel checks universal walk rules, numerical claims and nonempty permission implications. The structural checker "
        "binds operands, branch decisions and selected instructions to the AIR.",
        "Unresolved calls, open bodies and their callers receive no certificate from the host policy. "
        "Uncompiled code, callback entry coverage, foreign implementations and the linked program remain outside this result.",
    ]


def propagate_results(bodies, saved):
    """Derive a postcondition only when every return already establishes it.

    Iteration starts without any assumed result. Callee status still goes
    through the normal closure checker. A call to an open body needs
    a separate contextual proof even if it has a postcondition. Snapshot ordering is irrelevant to the fixed point.
    """
    access_scalar.specialize(bodies)
    writers = {k: b.writer for k, b in bodies.items() if b.writer}
    users = defaultdict(set)
    for k in saved:
        old = bodies[k]
        if old.scalar_sites or (old.fresh and any(e.target in writers for e in old.calls)):
            r = access_capture.decode(zlib.decompress(saved[k]))
            b = analyze(r, old.record, specialized=old.scalar_sites, writers=writers)
            b.request, b.scalar_code, b.loan = old.request, old.scalar_code, old.loan
            bodies[k] = b
        for e in bodies[k].calls:
            users[e.target].add(k)
    summaries = {k: (b.params, b.post) for k, b in bodies.items() if b.post is not None}
    types = {k: b.result_type for k, b in bodies.items()}
    new = set(summaries)
    while new:
        affected = set()
        for k in new:
            affected.update(users.get(k, ()))
        new = set()
        for k in sorted(affected):
            old = bodies[k]
            r = access_capture.decode(zlib.decompress(saved[k]))
            current = analyze(r, old.record, summaries, old.scalar_sites, writers, result_types=types)
            current.scalar_code = old.scalar_code
            require(old.post is None or old.post == current.post, "nonmonotone result inference")
            current.request, current.loan = old.request, old.loan
            bodies[k] = current
            if k not in summaries and current.post is not None:
                summaries[k] = current.params, current.post
                new.add(k)


def read_graph(project, path):
    header, bodies, config, files = {}, {}, None, {}
    saved, uses, control, returned, issuers = {}, {}, {}, {}, set()
    growth = {}
    schema = None
    for raw, r in access_capture.read(path, header):
        schema = schema or r["schema"]
        require(schema == r["schema"], "mixed access projection versions")
        name = r["name"]
        label, sep, index = name.rpartition("#")
        require(label and sep and re.fullmatch(r"0|[1-9][0-9]*", index), "expected indexed AIR")
        key = int(index)
        require(key not in bodies, "duplicate function ID")
        current = r["configuration"]
        if config is None:
            config = current
            require(config["arch"] == "aarch64" and config["pointerBits"] == 64 and
                    config["os"] == "macos" and config["endianness"] == "little",
                    "expected Apple Silicon configuration")
        require(encoded(current) == encoded(config), "mixed AIR configurations")
        file = r["sourceFile"]
        require(isinstance(file, str) and file and re.fullmatch("[0-9a-f]{64}", r["sourceSha256"]),
                "invalid source identity")
        if file not in files:
            base = project / "src"
            src = base / file
            files[file] = (digest(src.read_bytes()) if not Path(file).is_absolute() and
                           ".." not in Path(file).parts and src.is_file() and src.resolve() == src else None)
        try:
            body = bodies[key] = analyze(r, digest(raw))
            body.scalar_code = access_scalar.program(r, body)
            body.request = access_request.recognize(r)
            if candidates := access_allocation.identify(r, body):
                uses[key] = candidates
            body.loan = access_loan.recognize(r)
            access_result.recognize(r, body)
            access_fill.recognize(r, body)
            if body.calls and (body.prefix or body.barrier is None):
                saved[key] = zlib.compress(raw, 1)
            if access_capture.version(r) >= 10 and (
                    access_text.candidate(r) or access_search.candidate(r) or body.post in ("aggregate", "record")
                    or body.function_stores or access_callback.candidate(r) or body.inverses or body.context or body.struct_args
                    or any(e.erasure for e in body.calls)
                    or any(e.projections for e in body.calls)):
                returned[key] = saved.get(key) or zlib.compress(raw, 1)
            if access_issuer.candidate(r):
                issuers.add(key)
                if key not in returned:
                    returned[key] = saved.get(key) or zlib.compress(raw, 1)
            if access_growth.candidate(r):
                growth[key] = returned.get(key) or saved.get(key) or zlib.compress(raw, 1)
            error_leaf = (access_capture.version(r) >= 9 and not body.calls and not body.barrier and
                          len(body.params) == 2 and body.params[1][1] == "error_set")
            if ((body.calls or error_leaf) and access_capture.version(r) >= 8 and
                    any(n and n[0] in ("cond_br", "switch_br", "try", "try_cold") for n in r["instructions"])):
                control[key] = returned.get(key) or saved.get(key) or zlib.compress(raw, 1)
        except (ValueError, IndexError, KeyError, TypeError, AttributeError, RecursionError) as e:
            raise Unsupported(f"invalid access projection for {name}: {e}") from e
    require(bodies, "empty access graph")
    if header:
        require(header["zig"] == (ROOT / ".zigversion").read_text().strip() and
                header["target"] in TARGETS and config["optimize"] == "ReleaseFast",
                "unsupported access stream configuration")
        adapter = ROOT / "tools/guillotine_modules.zig"
        require(header["adapter"] == digest(adapter.read_bytes()), "wrong module adapter")
    bound = {i for i, b in bodies.items() if files[b.source] == b.sha}
    require(bound, "no project source matches the capture")
    propagate_results(bodies, saved)
    for key, stream in saved.items():
        if bodies[key].context or any(e.projections or (e.target in bodies and bodies[e.target].enclosing)
                                      for e in bodies[key].calls):
            returned[key] = stream
    if any(b.relay_exits for b in bodies.values()):
        for key, stream in saved.items():
            b = bodies[key]
            if b.post in ("forwarded", "record") or "forwarded" in b.instantiations.values():
                returned[key] = stream
    for key in bound:
        bodies[key].source_bound = True
    for key, stream in growth.items():
        bodies[key].growth = stream
    for key in issuers:
        bodies[key].issuer = True
    for key, stream in returned.items():
        bodies[key].returned = stream
    for key, stream in control.items():
        b = bodies[key]
        b.control = stream
        if any(e.target in bodies and bodies[e.target].enclosing for e in b.calls):
            b.returned = stream
    for key, sites in uses.items():
        bodies[key].allocations = sites
    return header, bodies, config, bound


def bind(project, header, bodies, bound, host, target):
    """Only foreign starts use the manifest. The solver never sees it."""
    require(header and header["target"] == target and header["revision"] == host["revision"],
            "host and capture must have the same target and revision")
    require(not subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "src"], cwd=project).returncode,
            "changed Zig sources in pinned checkout")
    signatures = air_host._signatures(air_host._sources(project))
    selection = {}
    for e in host["entries"]:
        file = e["file"].removeprefix("src/")
        if file in TARGETS[target]:
            selection[file[:-4] + "." + e["name"]] = e
    require(sorted(selection) == header["roots"], "host entry population mismatch")
    result = {}
    for k, body in bodies.items():
        e = selection.get(body.name.rpartition("#")[0])
        if e is None:
            continue
        name = e["name"]
        require(k in bound and "src/" + body.source == e["file"] and
                body.sha == host["sources"][body.source], "unbound export")
        body.immediate_abi = access_total.signature(name, e["signature"], body)
        params = signatures[name][2]
        require(len(params) == len(body.params), f"{name}: ABI argument mismatch")
        require(name not in result, "ambiguous export")
        permissions = {}
        for i, (arg, spelling) in enumerate(params):
            if arg in e["pointers"]:
                mode, extent = e["pointers"][arg]
                ty = body.params[i]
                # Never treat opaque handles, callback tables whose effects are
                # unknown or release tokens as typed cells.
                cell = extent == "1" and ty[1] == "one"
                span = counted(body.params, i) and extent == params[i+1][0] and params[i+1][1] == "usize"
                if (mode in (READ, WRITE) and (cell or span) and
                        ty[4] == spelling.startswith("?") and ty[5] and
                        (mode == READ or not ty[3])):
                    permissions[i] = mode
        result[name] = (k, permissions)
    require(len(result) == len(selection), "missing compiled host export")
    return result


def compare_population(header, config, bodies, bound, scope):
    """Cross-check complete site *populations*, never import proof facts.

    The second compilation can have different InternPool IDs and repeated
    display names. Retain per-caller multisets of instruction positions,
    target identities, unvisited/opaque sites and source identities.
    """
    require(header and scope["format"] == "zag/air-scope/1" and scope["schema"] == "zag.air-inventory.v2"
            and all(header[k] == scope[k] for k in ("revision", "zig", "adapter", "target")),
            "incompatible population or revision")
    configs = scope["configurations"]
    require(len(configs) == 1 and encoded(next(iter(configs.values()))) == encoded(config),
            "different population configuration")

    def label(name):
        s, sep, suffix = name.rpartition("#")
        require(s and sep and suffix.isdecimal(), "missing population ID")
        return s

    require(sorted(map(label, scope["roots"])) == header["roots"], "changed population roots")
    nodes = scope["records"]
    prior = {k: (label(k), n["source"], n["sourceHash"], n["sourceBound"]) for k, n in nodes.items()}
    current = {k: (label(b.name), b.source, b.sha, k in bound) for k, b in bodies.items()}
    expected, found = Counter(), Counter()
    for k, n in nodes.items():
        require(n["configuration"] in configs, "unexpected population configuration")
        calls = tuple(sorted((pc, prior[dst]) for pc, dst in n["calls"]))
        opaque = tuple(sorted(n["unknownCalls"] + [pc for pc, _ in n["missing"]]))
        expected[prior[k], calls, opaque] += 1
    for k, b in bodies.items():
        # The independent compiler inventory describes the original
        # indirect call. A proved dispatch never changes that evidence.
        calls = tuple(sorted((e.pc, current[e.target]) for e in b.calls
                             if e.target in current and e.pc not in b.dispatch))
        opaque = tuple(sorted(e.pc for e in b.calls if e.target not in current or e.pc in b.dispatch))
        found[current[k], calls, opaque] += 1
    require(expected == found, f"population mismatch: {(expected-found).total()} missing and "
            f"{(found-expected).total()} extra or changed caller groups")
    return dict(bodies=found.total(), directSites=sum(len(c)*v for (_, c, _), v in found.items()),
                unresolvedSites=sum(len(u)*v for (_, _, u), v in found.items()))



def duplicate_input(body, edge, callee):
    """Recognize a typed borrow of the exact caller count at the first call.

    Keep these prerequisites separate from an admitted body. Its caller
    must still discharge them. A prior open effect gives no such prefix.
    """
    if not body.prefix or body.prefix[0][0] is not edge or len(edge.actual) != 2:
        return None
    _, local, nevents, nbounds = body.prefix[0]
    arg = edge.actual[1]
    if (nbounds or not arg or arg.ty != callee.params[1] or not counted(body.params, arg.root)
            or arg.path != (("span", arg.root+1),) or body.params[arg.root][4]
            or local.get(arg.root) != READ or any(x != READ for x in local.values())):
        return None
    events = body.events[:nevents]
    if (not any(mode == READ and root == arg.root for _, mode, root in events)
            or any(mode not in (READ, "initialize") for _, mode, _ in events)
            or any(body.params[p][1] == "many" and p != arg.root for p in local)):
        return None
    return dict(at=edge.pc, target=edge.target, root=arg.root, length=arg.path[0][1], input=body.params[arg.root],
                view=arg.ty, requires=local, events=events)


def immutable_inputs(bodies, result):
    """One descriptor per direct edge and formal, including open sites."""
    inputs = []
    duplicates = {u["caller"]: u for u in result.get("allocationUses", []) if "duplicate" in u}
    proven, pending, borrowed = [], [], {}
    for k, b in bodies.items():
        if not b.immutable and not duplicates:
            continue
        for edge in b.calls:
            if edge.target not in bodies:
                continue
            pc = edge.pc
            callee = bodies[edge.target]
            if b.immutable:
                for p in range(len(edge.actual)):
                    item = b.immutable.get((pc, p))
                    if item is None:
                        continue
                    origin, table = item
                    require(len(edge.actual) == len(callee.params) and callee.params[p] == origin.ty
                            and edge.actual[p] == origin, "unbound immutable argument signature")
                    inputs.append((k, pc, edge.target, p, origin.root, origin.ty, callee.params[p], table))
            if edge.target in duplicates:
                copy = duplicates[edge.target]
                view = result["requestedSlices"][copy["layout"]]
                src = b.immutable.get((pc, 1))
                if src and src[1][4] == view["stride"]:
                    proven.append((k, pc, edge.target))
                elif borrow := duplicate_input(b, edge, callee):
                    borrowed[k] = borrow
                else:
                    pending.append((k, pc, edge.target))
    if inputs:
        result["immutableArguments"] = sorted(inputs)
        result["immutableBoundary"] = (
            "Only the exact argument on the listed call has a read-only view of defined scalar elements. "
            "The compiler supplies its constant identity, alignment and backing object. The kernel checks "
            "the view length, capacity, stride and storage size. Distinct identities need not be disjoint. "
            "A source operand in an open caller does not close the call.")
    if duplicates:
        result.update(duplicateSources=sorted(proven), duplicateBorrows=borrowed, otherDuplicateCalls=sorted(pending))
        result["duplicateBoundary"] = (
            "The structural checker follows a slice length into allocation and a successful payload into "
            "memcpy and return. Given readable input and a successful allocation of a fresh, live, aligned, "
            "disjoint writable destination of the requested extent, the kernel checks the copy's logical "
            "byte effects and frame starting after allocation. The copy step on failure changes no bytes. "
            "Address fit, the equality of source, requested and delivered lengths across the ABI, "
            "continued source validity and contents through the callback, storage and lifetime remain premises. "
            "The proof assigns no defined value to padding. Counted borrows require the listed reads.")


def report(bodies, bound, entries):
    active, stopped = solve(bodies)
    partial = prefixes(bodies, active)
    projections = access_control.extend(bodies, active, partial)
    roots = {}
    for name, (k, permissions) in entries.items():
        if k in active:
            missing = {p: op for p, op in active[k].items()
                       if p in bodies[k].minima or (bodies[k].enclosing and p == bodies[k].enclosing["position"])
                       or (bodies[k].context and p == bodies[k].context["position"])
                       or permissions.get(p) != (WRITE if op == STORE else op)}
            status = "missing foreign premise" if missing else "conditional typed accesses"
            roots[name] = dict(id=k, status=status, missing=missing, supplied=permissions, requires=active[k])
        else:
            roots[name] = dict(id=k, status="open body")
    metrics = scope_counts(bodies, bound, entries, active, partial, projections)

    records, arithmetic = {}, {}
    for k, b in sorted(bodies.items()):
        row = dict(name=b.name, source=b.source, sourceSha256=b.sha, record=b.record,
                   sourceBound=k in bound, instructions=b.instructions,
                   calls=[[e.pc, e.target] for e in b.calls])
        if b.scalar_sites:
            row["scalarInvocations"] = {}
            for pc, trace in sorted(b.scalar_sites.items()):
                key = tuple(step[2:] for step in trace["steps"])
                label = arithmetic.setdefault(key, f"ScalarPath{len(arithmetic)}")
                row["scalarInvocations"][pc] = dict(trace, claim=label)
        if k in active:
            if b.fill:
                row["arrayFill"] = b.fill
            if b.construction:
                row["construction"] = b.construction
            if b.post == "tagged":
                row["taggedReturns"] = sorted(b.tagged_returns)
                row["taggedExits"] = b.tag_exits
            if b.post == "record":
                row["directReturns"] = b.direct_returns
                row["normalExits"] = b.direct_exits
            row.update(**spans(bodies, active, b, active[k], b.calls, len(b.events)), requires=active[k], local=b.events, bounds=b.bounds,
                       result=postcondition(b.post),
                       instantiations={pc: postcondition(post) for pc, post in b.instantiations.items()}, transfers=[
                [edge.pc, p, edge.actual[p].root, mode]
                for edge in b.calls if edge.pc not in b.scalar_sites for p, mode in sorted(active[edge.target].items())])
        else:
            row["open"] = stopped[k]
            if k in projections:
                b, row["control"] = projections[k]
            if k in partial:
                row["prefix"] = prefix_record(bodies, active, b, partial[k])
        if k in active:
            metadata(b, row, complete=True)
        records[k] = row
    declarations = outputs = 0
    for row in records.values():
        scope = row.get("prefix", row)
        declarations += len(scope.get("freshSlots", {}))
        if "outputSlots" in scope:
            calls = dict(scope["calls"])
            for pc in scope["outputSlots"]:
                target = calls[pc]
                records[target]["wholeStore"] = bodies[target].writer
                outputs += 1
    result = dict(counts=metrics, entries=roots, barriers=dict(Counter(reason for _, reason in stopped.values())),
                  conditionalBodies=sorted(active), records=records)
    result.update(access_relay.derive(bodies, active, records))
    result.update(access_text.derive(bodies, active))
    result.update(access_total.derive(bodies, active, bound))
    result.update(access_callback.derive(bodies, active, bound, records))
    result.update(access_parent.derive(bodies, result, projections))
    result.update(access_route.derive(bodies, result))
    result.update(access_argument.derive(bodies, result, projections))
    result.update(access_context.derive(bodies, result, projections))
    result.update(access_issuer.derive(bodies, result))
    result.update(access_growth.derive(bodies, result))
    result.update(access_search.derive(bodies, active, result))
    if projections:
        result["controlBoundary"] = (
            "A projected prefix is checked only on paths to its listed calls. The structural checker derives "
            "all incoming edges from structured AIR and rebuilds permissions on the predecessor closure. "
            "The kernel proves every point of every finite trace ending there is covered under those premises. "
            "Neither the omitted arms nor a complete return are certified.")
    fills = sum(bodies[k].fill is not None for k in active)
    if fills:
        result["arrayFills"] = fills
        result["fillBoundary"] = (
            "The structural checker binds a zero-based loop, one unconditional store per step, no skipped "
            "elements and a full-array result copy. The kernel proves initialization by induction, bounds "
            "and the byte extent. Scalar arithmetic within each stored expression remains a premise.")
    if declarations:
        result["freshDeclarations"] = declarations
        result["outputCalls"] = outputs
        result["outputBoundary"] = (
            "An undefined declaration supplies fresh private storage without a read permission. "
            "The checker identifies immediate, exclusive output calls and one unconditional full store. "
            "The kernel checks type and slot identity and the initialization update. "
            "Private slot freshness, lifetime and control flow are structural premises.")
    result.update(access_loan.link(bodies))
    for name in ("staticTables", "guardCeilings", "reducedIndices"):
        n = sum(len(row.get("prefix", row).get(name, {})) for row in records.values())
        if n:
            result[name] = n
    if "staticTables" in result:
        result["tableBoundary"] = (
            "The exporter supplies immutable storage identity, initialization, length and stride at offset zero. "
            "The kernel checks that the view and its elements fit those dimensions. The structural checker "
            "supplies the index and dominating comparisons.")
    if "scalarSites" in metrics["all"]:
        result["scalarBoundary"] = (
            "The kernel checks the arithmetic for literal scalar paths. The structural checker binds calculations "
            "to branch decisions. Defined scalar evaluation and defined other arguments remain premises. "
            "Only the indicated invocations can use these facts. Invocations beyond checked prefixes do not "
            "establish caller safety. Nested calls are witnesses only.")
    limited = sum(bool(r.get("prefix", r).get("minimumElements")) for r in records.values())
    if limited:
        result["minimumContracts"] = limited
        result["minimumBoundary"] = (
            "Uncounted many-item pointers with fixed indices require an explicit minimum number of live, "
            "initialized elements starting at the formal. A write needs exclusive storage. Caller requirements "
            "cover all local and transferred demands. These minima are never granted at a foreign entry.")
    selections = sum(len(r.get("prefix", r).get("selections", [])) for r in records.values())
    variants = sum(bodies[k].post == "tagged" for k in active)
    if selections or variants:
        result["selectedValues"] = selections
        result["taggedResults"] = variants
        result["taggedUses"] = sum(post == "tagged" for row in records.values()
                                   for post in row.get("prefix", row).get("instantiations", {}).values())
        result["flowBoundary"] = (
            "The structural checker identifies all normal returns, dominating tests on the same value and "
            "defined operands at every continuing branch. The kernel checks each distinct tag implication "
            "and predecessor count. Only defined representations transfer. Pointee access stays separate.")
    direct = sum(bodies[k].post == "record" for k in active)
    if direct:
        result["directResults"] = direct
        result["directUses"] = sum(post == "record" for row in records.values()
                                   for post in row.get("prefix", row).get("instantiations", {}).values())
        result["directCopies"] = sum(len(row.get("prefix", row).get("directStores", [])) for row in records.values())
        result["directBoundary"] = (
            "The compiler and structural checker supply struct fields, defined operands, empty constant views "
            "and all normal returns. The kernel checks complete field coverage, zero lengths and type identity "
            "for recorded stores. A caller can use the returned representation. Embedded pointers receive "
            "no access or lifetime permission.")
    fresh = sum(bodies[k].construction is not None for k in active)
    if fresh:
        result["constructedResults"] = fresh
        result["resultBoundary"] = (
            "Straight-line result constructors require a fresh ABI result slot. The structural checker "
            "extracts runtime field paths and defined stores. The kernel checks path coverage and store "
            "ends against the slot size. Padding and the targets of pointer fields receive no guarantee.")
    requests = dict(access_request.link(bodies, active))
    if requests:
        result["byteRequests"] = requests
        layouts = dict(access_request.layout_paths(bodies, requests))
        if layouts:
            result["requestedSlices"] = layouts
            if paths := access_allocation.connect(bodies, layouts):
                result.update(paths)
                result["allocationBoundary"] = (
                    "Assuming a defined receiver, count and returned result, each listed caller checks the same "
                    "allocation result, returns immediately on error and selects the payload only on success. "
                    "The kernel checks tag identity and the logical element extent at the linked byte factor. "
                    "The structural checker supplies operand identity, control, forwarded returns and any "
                    "immediate fill. Earlier computation, ABI conversion, address validity, allocator behavior, "
                    "storage, lifetime and later uses remain open. These calls receive no access permission.")
            result["sliceBoundary"] = (
                "Slice evidence checks that the caller forwards its exact count, propagates an error out "
                "of the success arm and constructs its slice at offset zero with that count. The kernel "
                "compares element stride to the byte factor. The pointer, storage, alignment, initialized "
                "contents and final ABI conversion remain open.")
        other = "layout outside the listed slices" if layouts else "source element layout"
        result["requestBoundary"] = (
            "Each byte request checks the compiled multiplier, error branches, dispatch count and local "
            "undefined fill length on ordinary return. Scale is the literal factor in the caller. The zero-size "
            f"return value, {other}, allocator identity, callback safety, alignment, storage, "
            "lifetime and callers outside the matched path remain open. This grants no memory permissions.")
    immutable_inputs(bodies, result)
    result.update(access_frame.derive(bodies, active, result))
    return result


def verify(opts):
    project = opts.checkout.resolve(strict=True)
    require(bool(opts.host_policy) == bool(opts.target), "specify --host-policy and --target together")
    header, bodies, config, bound = read_graph(project, opts.air)
    entries, host = {}, None
    if opts.host_policy:
        host = air_host.verify(project, opts.host_policy.read_bytes(), opts.timeout)
        entries = bind(project, header, bodies, bound, host, opts.target)
    elif header:
        raise Unsupported("Guillotine stream requires --target and --host-policy")
    population = None
    if opts.against_scope:
        population = compare_population(header, config, bodies, bound,
                                        json.loads(opts.against_scope.read_bytes(), object_pairs_hook=_object))
    data = report(bodies, bound, entries)
    project_scope = None
    if header and any(b.function_type is not None for b in bodies.values()):
        project_scope = project, host, opts.target
        data["projectInventory"] = access_project.inventory(project, header["revision"], bodies, data)
        if opts.target == "evmc":
            data["evmcMethods"] = access_project.evmc_methods(host, data, bodies)
    with tempfile.TemporaryDirectory(prefix="zag-access-") as work:
        groups = call_closure.bindings(data, bodies, entries, project_scope=project_scope)
        theorem = call_closure.verify(Path(work), opts.timeout, groups)
    return dict(format="zag/air-access/1", status="conditional", complete=False, scope=header,
                host=host, population=population, configuration=config,
                boundary=boundary("constructedResults" in data or "directResults" in data, "taggedResults" in data,
                                  "staticText" in data, "immediateReturns" in data or bool(data.get("receiverReturns"))),
                induction=theorem, **data)


def run(opts, publish):
    require(not (opts.against and opts.record), "choose --record or --against")
    try:
        data = verify(opts)
    except (TypeError, KeyError, IndexError, AttributeError, RecursionError) as exc:
        raise Unsupported(f"incomplete access capture: {exc}") from exc
    raw = encoded(data)
    if opts.against:
        require(raw == opts.against.read_bytes(), "AIR access receipt mismatch")
    if opts.record:
        publish([(opts.record, raw, False)])
    if opts.json:
        print(raw.decode(), end="")
    else:
        c = data["counts"]["all"]
        print(f"Conditional typed accesses · {c['admitted']} of {c['bodies']} bodies · {c['open']} open")
        site_label = "Resolved" if data.get("resolvedDispatch") else "Direct"
        print(f"{site_label} calls in admitted callers {c['admittedDirectSites']} · "
              f"with permission transfer {c['withPermissionTransfer']} · unresolved sites {c['unresolvedSites']}")
        print(f"Additional {site_label.lower()} sites before open effects · {c['prefixDirectSites']} · "
              f"with permission transfer {c['prefixTransfers']} · remaining {site_label.lower()} sites {c['openDirectSites']}")
        if "directClosure" in data["counts"]:
            d = data["counts"]["directClosure"]
            bound = sum(v["status"] == "conditional typed accesses" for v in data["entries"].values())
            print(f"From exports · {d['admitted']} of {d['bodies']} reachable bodies · "
                  f"{d['admittedDirectSites']} complete-body and {d['prefixDirectSites']} prefix calls of "
                  f"{d['directSites']} {site_label.lower()} calls · {d['unresolvedSites']} unresolved")
            print(f"Foreign entries with access requirements supplied · {bound} of {len(data['entries'])}")
        if "staticTables" in data or "guardCeilings" in data or "reducedIndices" in data:
            print(f"Immutable table reads · in admitted bodies {c.get('tableReads', 0)} · "
                  f"in prefixes {c.get('prefixTableReads', 0)}")
            print(f"Array and table indices including prefixes · direct guards {data.get('guardCeilings', 0)} · "
                  f"quotient or remainder bounds {data.get('reducedIndices', 0)}")
            if "tableBoundary" in data:
                print("  " + data["tableBoundary"])
        if "countedLoans" in data:
            rows = data["countedLoans"].values()
            print(f"Counted loans · caller bodies {len(rows)} · paired returns {sum(len(q['exits']) for q in rows)} · "
                  f"unmatched direct calls to these endpoints {len(data['otherCounterCalls'])} · "
                  f"{sum(len(q['unresolved']) for q in rows)} unreachable instructions open")
            print("  " + data["loanBoundary"])
        if "scalarSites" in c:
            print(f"Scalar invocations · {c['scalarSites']} · included in complete bodies {c['admittedScalarSites']} · "
                  f"in prefixes {c['prefixScalarSites']}")
            print("  " + data["scalarBoundary"])
        if "minimumContracts" in data:
            print(f"Minimum span contracts including prefixes · {data['minimumContracts']}")
            print("  " + data["minimumBoundary"])
        if "arrayFills" in data:
            print(f"Private arrays fully initialized by loops · {data['arrayFills']}")
            print("  " + data["fillBoundary"])
        if "outputBoundary" in data:
            print(f"Fresh declarations including prefixes · {data['freshDeclarations']} · "
                  f"whole-object output calls {data['outputCalls']}")
            print("  " + data["outputBoundary"])
        if "flowBoundary" in data:
            print(f"Optional or error union results · {data['taggedResults']} callees · "
                  f"{data['taggedUses']} calls including prefixes · {data['selectedValues']} selections")
            print("  " + data["flowBoundary"])
        if "forwardedResults" in data:
            print(f"Forwarded struct results · {len(data['forwardedResults'])} wrappers · "
                  f"{data['forwardedUses']} calls including prefixes · {data['forwardedCopies']} stores")
            print("  " + data["forwardedBoundary"])
        if "directResults" in data:
            print(f"Direct struct results · {data['directResults']} callees · {data['directUses']} calls including prefixes · "
                  f"{data['directCopies']} typed stores")
            print("  " + data["directBoundary"])
        if "constructedResults" in data:
            print(f"Initialized aggregate results · {data['constructedResults']}")
            print("  " + data["resultBoundary"])
        if "byteRequests" in data:
            print(f"Checked byte request paths · {len(data['byteRequests'])} · allocator obligations remain open")
            print("  " + data["requestBoundary"])
            if "requestedSlices" in data:
                print(f"Slice counts and ABI strides matched to requests · {len(data['requestedSlices'])}")
                print("  " + data["sliceBoundary"])
        if "tableSearches" in data:
            print(f"Bounded table searches · {len(data['tableSearches'])} loops · "
                  f"{len(data['searchCallers'])} checked callers · {len(data['otherSearchCalls'])} other direct uses")
            print("  " + data["searchBoundary"])
        if "immediateReturns" in data:
            full = data["immediateReturns"]
            print(f"Whole immediate AIR executions · {len(full)} bodies · "
                  f"{sum(e['id'] in full for e in data['entries'].values())} exports")
            print("  " + data["immediateBoundary"])
        if "evmcMethods" in data:
            methods = data["evmcMethods"]
            for name, row in methods["methods"].items():
                result = f" · returns {row['value']}" if "bodyProof" in row else ""
                print(f"EVMC {name} · {row['status']}{result} · dispatch {row['dispatch']}")
            print("  " + methods["boundary"])
        if "projectInventory" in data:
            coverage = data["projectInventory"]
            possible = coverage["possibleClosure"]
            print(f"Git inventory · {coverage['withBodies']} of {coverage['tracked']} Zig files have matching AIR · "
                  f"{coverage['withoutBodies']} have none")
            starts = "stored addresses and table members" if "methodTargets" in coverage else "stored addresses"
            print(f"Exports plus {starts} · {possible['admitted']} of {possible['bodies']} bodies · "
                  f"{possible['openSites']} open resolved sites · {possible['unresolvedSites']} unresolved")
            incoming = coverage["incoming"]["counts"]
            print(f"Known calls into project code · {incoming['body']} in admitted bodies · "
                  f"{incoming['prefix']} in prefixes · {incoming['open']} open")
            print("  " + coverage["boundary"])
        if "parentRequirements" in data:
            sites = data["parentCalls"]
            print(f"Enclosing objects · {len(data['parentRequirements'])} entry requirements · "
                  f"{len(data['localParents'])} local recoveries · {len(data['openParents'])} open inverses")
            print(f"Parent transfers · {sum('claim' in s for s in sites)} of {len(sites)} calls · "
                  f"{len(data['parentFactories'])} conditional method links")
            print("  " + data["parentBoundary"])
        if "inverseReturns" in data:
            routes = data["guardedParents"]
            print(f"Enclosing routes · {len(data['inverseReturns'])} exact returns · "
                  f"{len(data['forwardedParents'])} forwarded premises · {len(routes)} conditional guards · "
                  f"{sum('read' in s for s in routes)} subsequent reads · "
                  f"{len(data['otherParentRoutes'])} other calls")
            print("  " + data["routeBoundary"])
        if "structBoundary" in data:
            operands = data["structArguments"]
            print(f"Constant struct witnesses · {sum('claim' in x for x in operands)} of {len(operands)} "
                  f"checked · {len(data['missingStructArguments'])} opaque struct arguments without evidence")
            print("  " + data["structBoundary"])
        if "contextBoundary" in data:
            sites = data["contextCalls"]
            print(f"Typed context entries · {len(data['contextRequirements'])} premises · "
                  f"{sum('claim' in s for s in sites)} of {len(sites)} caller sites checked")
            print("  " + data["contextBoundary"])
        if "issuerBoundary" in data:
            print(f"Enclosing producers · {len(data['projectionResults'])} success results · "
                  f"{len(data['projectionWrappers'])} forwarding wrappers · "
                  f"{len(data['projectionOthers'])} other direct sites · "
                  f"{len(data['receiverUpdates'])} receiver updates")
            print(f"Immutable methods at calls · {len(data['methodArguments'])} member references · "
                  f"{len({v['target'] for v in data['methodArguments']})} distinct targets")
            print("  " + data["issuerBoundary"])
        if "capacityPaths" in data:
            print(f"List growth · {len(data['capacityPaths'])} checked index joins · "
                  f"{sum(len(r['requires']) for r in data['capacityPaths'].values())} open helper sites")
            print("  " + data["capacityBoundary"])
        if "functionStores" in data:
            methods = data["functionStores"]
            print(f"Stored function addresses · {len(methods)} sites · "
                  f"{len({x['target'] for x in methods})} distinct targets · "
                  f"{len(data['receiverReturns'])} total receiver proofs · "
                  f"{sum(x['checked'] for x in data['resolvedDispatch'])} checked indirect sites")
            print("  " + data["callbackBoundary"])
        if "staticText" in data:
            print(f"Static NUL-terminated results · {len(data['staticText'])} bodies · "
                  f"{data['staticTextUses']} checked calls")
            print("  " + data["textBoundary"])
        if "controlBoundary" in data:
            print(f"Additional prefix sites from control flow · {c['projectedSites']} in {c['projectedBodies']} bodies")
            print("  " + data["controlBoundary"])
        if "immutableArguments" in data:
            print(f"Immutable slice arguments · {len(data['immutableArguments'])}")
            print("  " + data["immutableBoundary"])
        if "duplicateSources" in data:
            print(f"Allocation and copy · immutable inputs {len(data['duplicateSources'])} · "
                  f"counted borrows {len(data['duplicateBorrows'])} · "
                  f"source arguments open {len(data['otherDuplicateCalls'])}")
            print("  " + data["duplicateBoundary"])
        if "recordFrames" in data:
            print(f"Conditional record updates · {len(data['recordFrames'])} · "
                  f"other immutable copy sites {len(data['otherRecordCopies'])} · allocator obligations open")
            print("  " + data["frameBoundary"])
            if data["firstErrorHandlers"]:
                print(f"First-error retention · {len(data['firstErrorHandlers'])} handlers · "
                      f"{data['firstErrorUses']} conditional calls")
        if "allocationUses" in data:
            uses = data["allocationUses"]
            print(f"Allocation callers · checked result branches {len(uses)} · "
                  f"forwarding bodies {len(data['allocationWrappers'])} · "
                  f"immediate fills {sum('fill' in u for u in uses)} · "
                  f"open direct sites at these targets {len(data['otherAllocationCalls'])}")
            print("  " + data["allocationBoundary"])
        print("Call paths, permissions and element bounds · " + data["induction"]["replay"])
        print("Whole-program memory safety · incomplete")
        for reason in data["boundary"]:
            print("  " + reason)
    return int(opts.require_complete and not data["complete"])
