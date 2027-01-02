"""Infer local typed-access requirements from a structured access capture.

The trusted translator covers only the explicit reads and writes specified
here. A barrier is a reason the body is outside this proof, not a claim about
the behavior of that program. No manifest or symbol names enter this pass.
"""
from collections import Counter
from dataclasses import dataclass, field

from . import access_text
from .access_capture import version
from .air_graph import DEBUG_ONLY, DIRECT_CALLS
from .capture import require


CALL = DIRECT_CALLS | {"call_always_tail"}
FIELDS = {"struct_field_ptr", "ptr_slice_len_ptr", "ptr_slice_ptr_ptr"} | {
    f"struct_field_ptr_index_{i}" for i in range(4)}
CONTAINERS = {"block", "loop", "cond_br", "switch_br", "try", "try_cold"}
# No implicit admission of future tags. In particular, in-register array
# indexing, conversions from integer addresses, and pointer arithmetic need
# proofs outside these scalar rules.
SCALAR = DEBUG_ONLY | set("""
    add add_wrap add_sat sub sub_wrap sub_sat mul mul_wrap mul_sat
    div_float div_trunc div_floor div_exact rem mod min max
    add_with_overflow sub_with_overflow mul_with_overflow shl_with_overflow
    bit_and bit_or xor bool_and bool_or not shl shl_exact shl_sat shr shr_exact
    clz ctz popcount byte_swap bit_reverse int_cast trunc fptrunc fpext
    float_from_int int_from_float cmp_lt cmp_lte cmp_eq cmp_gte cmp_gt cmp_neq
    is_non_null is_null is_err is_non_err wrap_optional wrap_errunion_err
    wrap_errunion_payload unwrap_errunion_err unwrap_errunion_payload
    ret ret_safe repeat ptr_to_int slice_len slice_ptr error_cast agg_field_val
""".split())
UNARY = set("""
    wrap_errunion_payload wrap_errunion_err not int_cast trunc ctz clz byte_swap bit_reverse popcount
    int_from_ptr is_null is_non_null is_err is_non_err
""".split())
BINARY = set("""
    add add_wrap sub sub_wrap mul mul_wrap bit_and bit_or xor shl shr min max
    cmp_eq cmp_neq cmp_lt cmp_lte cmp_gt cmp_gte
""".split())
PTR = {"one", "many", "slice", "c"}
READ = "read"
WRITE = "write"
STORE = "preserving-store"
UPDATE = "update"


def merge(a, b):
    """Join requirements plus the guarantee of preserving initialization.

    STORE writes defined values but does not read. UPDATE reads initialized
    storage and only writes defined values. A plain WRITE can leave bytes
    undefined, so it cannot be combined with any read, in either order.
    """
    if not a or a == b:
        return b
    if WRITE in (a, b):
        return WRITE if STORE in (a, b) else None
    return UPDATE


@dataclass(frozen=True, slots=True)
class Origin:
    root: int           # nonnegative formal position, negative private slot
    ty: tuple
    path: tuple = ()

    def project(self, ty, key):
        return Origin(self.root, ty, self.path + (key,))


@dataclass(slots=True)
class Edge:
    pc: int
    target: int | None
    actual: tuple
    counts: tuple = ()
    floors: tuple = ()
    literals: tuple = ()
    output: tuple | None = None
    projections: dict | None = None
    erasure: dict | None = None


@dataclass(slots=True)
class Body:
    name: str
    source: str
    sha: str
    record: str
    params: tuple
    calls: list = field(default_factory=list)
    local: dict = field(default_factory=dict)
    events: list = field(default_factory=list)
    prefix: list = field(default_factory=list)
    control: bytes | None = None
    issuer: bool = False
    growth: bytes | None = None
    result_type: tuple = ()
    function_type: int | None = None
    convention: str | None = None
    function_stores: tuple = ()
    dispatch: dict = field(default_factory=dict)
    enclosing: dict | None = None
    context: dict | None = None
    inverses: tuple = ()
    cancellations: dict = field(default_factory=dict)
    relay_exits: list = field(default_factory=list)
    relay_stores: list = field(default_factory=list)
    result_layout: list | None = None
    returned: bytes | None = None
    source_bound: bool = False
    immediate_abi: bool = True
    post: Origin | str | None = None
    instantiations: dict = field(default_factory=dict)
    bounds: list = field(default_factory=list)
    static_tables: dict = field(default_factory=dict)
    ceilings: dict = field(default_factory=dict)
    reduced_indices: dict = field(default_factory=dict)
    request: dict | None = None
    allocations: dict = field(default_factory=dict)
    immutable: dict = field(default_factory=dict)
    struct_args: dict = field(default_factory=dict)
    missing_args: list = field(default_factory=list)
    loan: dict | None = None
    construction: dict | None = None
    direct_returns: list = field(default_factory=list)
    direct_exits: tuple = ()
    choices: list = field(default_factory=list)
    choice_cutoffs: dict = field(default_factory=dict)
    tagged_returns: list = field(default_factory=list)
    tag_exits: tuple = ()
    direct_stores: list = field(default_factory=list)
    fresh: dict = field(default_factory=dict)
    writer: tuple | None = None
    fill: dict | None = None
    minimum_sites: list = field(default_factory=list)
    minima: dict = field(default_factory=dict)
    static_extents: bool = False
    scalar_code: tuple | None = None
    scalar_sites: dict = field(default_factory=dict)
    barrier: tuple | None = None
    instructions: int = 0

    def stop(self, pc, why):
        if self.barrier is None:
            self.barrier = (pc, why)


def integer(x):
    return type(x) is int and x >= 0


def kind(t):
    require(isinstance(t, list) and len(t) in (2, 6) and integer(t[0]) and isinstance(t[1], str),
            "bad AIR access type")
    require((len(t) == 2 and t[1] not in PTR) or
            (len(t) == 6 and t[1] in PTR and integer(t[2]) and all(type(f) is bool for f in t[3:])),
            "bad AIR pointer flags")
    return tuple(t)


def single(t):
    return len(t) == 6 and t[1] == "one" and t[5]


def region(t):
    return len(t) == 6 and t[1] in {"one", "slice", "many"} and t[5]


def counted(params, i):
    # This is an inferred input precondition, never a fact derived merely
    # from the signature. Every caller must provide the *same* extent.
    return (0 <= i < len(params)-1 and region(params[i]) and params[i][1] == "many"
            and params[i+1] == (15, "int"))


def fixed_span(body, i):
    """Eligible for a minimum demand, never a source of storage by itself."""
    return (body.static_extents and 0 <= i < len(body.params)
            and region(body.params[i]) and body.params[i][1] == "many" and not counted(body.params, i))


def literal(k):
    return -4-k if type(k) is int and k <= -4 else None


def children(node):
    tag = node[0]
    if tag in {"block", "loop", "try", "try_cold"}:
        require(len(node) == 2 or (len(node) == 3 and tag in {"try", "try_cold"}), "invalid AIR block")
        return [node[1]]
    if tag == "cond_br":
        require(len(node) == 4, "invalid AIR conditional")
        return node[2:]
    if tag == "switch_br":
        require(len(node) >= 2, "invalid AIR switch")
        return node[1:]
    return ()


def parameter_positions(tab, main, params):
    """AIR omits one-possible-value parameters, even in the middle.

    The callee's ZIR parameter indices may also include comptime arguments.
    Match the surviving AIR types as an ordered subsequence of the actual
    function signature. Demand the same result searching from either end.
    """
    ids = [i for i, node in enumerate(tab) if node and node[0] == "arg"]
    if main[:len(ids)] != ids:
        return None

    def align(indices, slots):
        result = {}
        for i in indices:
            ty = kind(tab[i][1])
            pos = next((k for k in slots if params[k] == ty), None)
            if pos is None:
                return None
            result[i] = pos
        return result

    left = align(ids, iter(range(len(params))))
    right = align(reversed(ids), reversed(range(len(params))))
    return left if left == right else None


def immutable_arguments(r, tab):
    """Bind an opaque constant to one call argument, never to all -1s."""
    args = {}
    require(len(tab) <= 2**32, "AIR index exceeds Zig u32")
    items = r.get("immutableArguments")
    require(isinstance(items, list), "missing immutable operand inventory")
    for pc, p, desc, table in items:
        require(integer(pc) and pc < len(tab) and integer(p) and tab[pc] and tab[pc][0] == "call"
                and p < len(tab[pc][2]) and tab[pc][2][p] == -1 and (pc, p) not in args,
                "unmatched immutable operand")
        ty = kind(desc)
        require(ty[1] == "slice" and ty[3:] == (True, False, True) and
                isinstance(table, list) and len(table) == 6 and
                all(integer(n) and n < 2**64 for n in table), "invalid immutable argument type")
        ptr, child, size, capacity, stride, width = table
        require(ty[2] == child and 0 < size <= capacity <= 65536 and 0 < stride and
                stride * capacity <= width, "invalid immutable argument bounds")
        # A distinct namespace after all possible private slots. This
        # capability is used only at the call and can never be written.
        require(ptr < 2**32, "invalid Zig pointer identity")
        root = -(2**32)-1-ptr
        args[pc, p] = (Origin(root, ty, ("immutable",)), tuple(table))
    return args


def analyze(r, checksum, results=None, specialized=None, writers=None, *, selected=None, widen=None, result_types=None):
    params = tuple(map(kind, r["parameters"]))
    result = kind(r["result"])
    schema = version(r)
    v9, v8, v7, v6, v4, extended = (schema >= n for n in (9, 8, 7, 6, 4, 3))
    scalar_result = result[1] in {"int", "bool", "enum", "float"}
    tagged_result = v7 and (result[1] in ("optional", "error_union") or (len(result) == 6 and result[4]))
    branches = {}
    if v7:
        for pos, node in enumerate(r["instructions"]):
            if node and node[0] == "br":
                branches.setdefault(node[1], []).append((pos, node[2]))
    returns = []
    b = Body(r["name"], r["sourceFile"], r["sourceSha256"], checksum, params)
    b.result_type = result
    b.scalar_sites = specialized or {}
    b.static_extents = schema >= 5
    tab, main = r["instructions"], r["body"]
    require(isinstance(tab, list) and isinstance(main, list) and main, "missing AIR body")
    require(type(r["varargs"]) is bool, "invalid variadic flag")
    if r["varargs"]:
        b.stop(-1, "variadic function")
    from . import access_parent
    layouts = access_parent.layouts(r)
    if schema >= 12:
        b.inverses = tuple(pc for pc, n in enumerate(tab) if n and n[0] == "field_parent_ptr")
    if layouts and b.inverses and not b.barrier:
        b.enclosing = access_parent.receiver(r, layouts)
    if schema >= 11:
        from .access_callback import signatures, dispatch_site
        b.function_type, b.convention, b.function_stores = signatures(r)
    else:
        require(not {"functionType", "callingConvention", "functionStores"}.intersection(r),
                "unexpected function store metadata")
    if schema >= 10:
        access_text.validate(r)
    else:
        require("returnConstants" not in r, "unexpected return constants")
    if v8:
        b.immutable = immutable_arguments(r, tab)
    else:
        require("immutableArguments" not in r, "unexpected immutable operands")
    if v9:
        b.result_layout = r["resultLayout"]
        if b.result_layout is not None:
            require(result[1] == "struct" and isinstance(b.result_layout, list) and
                    len(b.result_layout) == 3 and b.result_layout[0] == result[0],
                    "wrong result layout type")
    else:
        require("resultLayout" not in r, "unexpected result layout")
    stores = Counter()
    for i, inst in enumerate(tab):
        if inst is None:
            continue
        require(isinstance(inst, list) and inst and isinstance(inst[0], str), "invalid access instruction")
        if inst[0] in ("store", "store_safe"):
            stores[inst[1]] += 1
        if inst[0] == "opaque_call":
            b.stop(i, "unvisited call")
            b.calls.append(Edge(i, None, ()))
    positions = parameter_positions(tab, main, params)
    if positions is None:
        positions = {}
        b.stop(-1, "runtime argument layout")
    from . import access_argument, access_context
    b.struct_args = access_argument.operands(r)
    if not b.inverses:
        b.context = access_context.entry(r, positions, params)
    erased = {}
    # Only one exact store dominates a recovered stack value. Any mutation
    # through an alias, derived field or call must be independently rejected.
    seen, origins, initialized, values, exits = set(), {}, {}, set(), {}
    declared, live_slots = set(), set()
    lengths, equal_word = {}, {}
    # The pinned Zig 0.17.1 InternPool.Index enum assigns u64 and usize
    # indices 9 and 15. They are unsigned words on this capture target.
    # Never strip a signed comparison, narrowing cast or unknown conversion.
    words = {(9, "int"), (15, "int")}
    unsigned = set()
    reductions = {}
    constructors = {}
    functions = {s[0]: s for s in b.function_stores}
    # A materialized pointer fact can survive only this straight-line
    # fragment. No call, control edge or unrelated write may intervene.
    loaded_functions = {}
    installed = {}
    linear = (len(functions) == 1 and selected is None and
              all(tab[i] and tab[i][0] in FIELDS | {"arg", "alloc", "load", "ptr_cast", "store",
                                                    "store_safe", "call", "ret"} for i in main) and
              sum(tab[i][0] == "call" for i in main) == 1)

    # Slots are keyed by their allocation and the exact typed subobject
    # path. Initializing a field does not initialize its enclosing struct.
    def ready(ptr):
        return any((ptr.root, ptr.path[:j]) in initialized for j in range(len(ptr.path)+1))

    def valid(k):
        return k <= -3 or k in values


    def subscript(pc, src, size, ceiling, facts):
        ref(src)
        known = literal(src)
        if known is not None:
            return ("array", known) if integer(size) and known < size else None
        if (src >= 0 and valid(src) and integer(size) and integer(ceiling)
                and ceiling < size and ceiling < 2**64):
            return "bounded", ceiling
        if (v6 and src >= 0 and valid(src) and integer(size) and
                (word := equal_word.get(src, src)) in unsigned):
            def upper(operand):
                return min(((key[1], test, *key[2:]) for (key, x), test in facts.items()
                            if x == operand and isinstance(key, tuple) and key[0] == "ceiling"), default=None)
            best = upper(word)
            if best and best[0] < size:
                b.ceilings[pc] = (word, *best)
                return "bounded", best[0]
            if word in reductions:
                how, operand, divisor = reductions[word]
                source = upper(operand) if how == "quotient" else (2**64-1, None, None, None)
                if source:
                    cap = source[0] // divisor if how == "quotient" else divisor-1
                    if cap < size:
                        b.reduced_indices[pc] = (word, how, operand, divisor, *source)
                        return "bounded", cap
        return None

    def payload(pc, src, variant, present, facts):
        fact = facts.get((("variant", variant, present), src))
        # Negative codes include non-unique constant classes. They
        # cannot witness identity between the tested value and payload.
        if not v7 or src < 0 or not fact or not valid(src):
            return False
        test, tag, arm = fact
        subject = tab[test][2] if tag in {"try", "try_cold"} else tab[test][1]
        require(subject == src, "wrong tag subject")
        b.choices.append(("arm", pc, src, test, tag, arm, variant, present, subject))
        values.add(pc)
        return True

    def count_arg(k):
        p = positions.get(equal_word.get(k, k))
        return p if p is not None and params[p] == (15, "int") else None

    def count_guard(ptr, index, bounded):
        if ptr and counted(params, ptr.root):
            return bounded.get((("count", ptr.root+1), index))
        return None

    def count_floor(ptr, bounded):
        if not ptr or ptr.path or not counted(params, ptr.root):
            return None
        # A fact is present only in control flow dominated by the true
        # comparison (or the complementary arm of the inverse test).
        key = ("count", ptr.root+1)
        return max(((literal(index)+1, pc) for (base, index), pc in bounded.items()
                    if base == key and literal(index) is not None and literal(index) < 2**64-1),
                   default=None)

    def ref(k):
        require(type(k) is int and (k < 0 or (k in seen and tab[k])), "bad SSA reference")
        ptr = origins.get(k)
        if ptr and ptr.root < 0 and ptr.root not in live_slots:
            b.stop(k, "expired private slot")
            return None
        return ptr

    def demand(pc, op, ptr, *, span=False, minimum=None):
        if ptr is None or not (region(ptr.ty) if span else single(ptr.ty)) or ptr.ty[4] or (op != READ and ptr.ty[3]):
            b.stop(pc, "unproved " + op + " origin")
            return False
        if ptr.root < 0:
            if op != READ or not ready(ptr):
                b.stop(pc, "unproved stack " + op)
                return False
        else:
            if b.params[ptr.root][1] == "many" and not counted(params, ptr.root):
                if not fixed_span(b, ptr.root):
                    b.stop(pc, "unknown extent")
                    return False
                if minimum is not None:
                    b.minimum_sites.append((len(b.events), pc, ptr.root, minimum))
                elif not ptr.path or not isinstance(ptr.path[0], tuple) or ptr.path[0][0] != "fixed":
                    b.stop(pc, "unproved minimum extent")
                    return False
            mode = merge(b.local.get(ptr.root), op)
            if not mode:
                b.stop(pc, "read with non-preserving write")
                return False
            if mode != READ and b.params[ptr.root][3]:
                b.stop(pc, "write to const parameter")
                return False
            b.local[ptr.root] = mode
        b.events.append((pc, op, ptr.root))
        return True

    # Before a loop, structured forward control flow permits the same
    # overapproximation for a prefix as for a complete body. No suffix
    # outside that prefix can execute before one of the selected sites.
    before_loop = True
    continuing = {}

    def ends(seq):
        # Only infer facts after a block whose normal continuations can
        # all be enumerated as explicit branches. A fallthrough path would
        # otherwise bypass the meet.
        if not seq:
            return False
        last = tab[seq[-1]]
        if last[0] in {"cond_br", "switch_br"}:
            return all(ends(arm) for arm in children(last))
        return last[0] in {"br", "ret", "ret_safe", "ret_load"}


    def walk(seq, nonnull, enclosing, bounded):
        nonlocal before_loop
        require(isinstance(seq, list), "bad access block")
        for order, pc in enumerate(seq):
            if selected is not None and pc not in selected:
                # Only the predecessor-closed projection may elide a
                # suffix. Preserve all original SSA identities and the
                # full store/exit inventories, including omitted arms.
                break
            previous = seq[order-1] if order else None
            require(integer(pc) and pc < len(tab) and pc not in seen and tab[pc],
                    "duplicate or missing AIR instruction")
            seen.add(pc)
            node = tab[pc]
            op = node[0]
            if op == "loop":
                before_loop = False
            if op == "arg":
                ty = kind(node[1])
                idx = positions.get(pc, len(params))
                if idx >= len(params) or params[idx] != ty or not integer(node[2]) or node[2] in declared:
                    b.stop(pc, "parameter identity")
                else:
                    if ty in words:
                        unsigned.add(pc)
                    declared.add(node[2])
                    values.add(pc)
                    if region(ty) and (ty[1] != "many" or counted(params, idx) or fixed_span(b, idx)):
                        origins[pc] = Origin(idx, ty)
            elif op == "alloc":
                ty = kind(node[1])
                if single(ty) and not ty[3] and not ty[4]:
                    live_slots.add(-pc-1)
                    origins[pc] = Origin(-pc-1, ty)
                    values.add(pc)
            elif op in ("store", "store_safe"):
                dst, src = node[1:]
                ptr, val = ref(dst), ref(src)
                installed.clear()
                loaded_functions.clear()
                fn = functions.get(pc)
                if fn and ptr:
                    require(ptr.ty == fn[5], "wrong function store pointer")
                    if (linear and ptr.root >= 0 and single(params[ptr.root]) and len(ptr.path) == 1
                            and integer(ptr.path[0]) and fn[4][3:] == (True, False, True)):
                        installed[ptr] = fn
                defined = valid(src) or fn is not None
                if ptr and b.instantiations.get(src) == "forwarded":
                    b.relay_stores.append((pc, src, dst, ptr.root, ptr.path, ptr.ty[2]))
                if ptr and b.instantiations.get(src) == "record":
                    b.direct_stores.append((pc, src, ptr.root, ptr.ty[2]))
                if ptr and ptr.root < 0 and single(ptr.ty) and not ptr.ty[3] and not ptr.ty[4]:
                    slot = -ptr.root-1
                    whole = (ptr.root, ())
                    if (v7 and before_loop and src == -2 and dst == previous == slot and
                            tab[dst][0] == "alloc" and not ptr.path and whole not in initialized):
                        # Declaring fresh private storage grants no read.
                        # A later undefined store still invalidates the
                        # proof, even when made through another pointer.
                        b.fresh[ptr.root] = (slot, pc, ptr.ty[0])
                        b.events.append((pc, "declare", ptr.root))
                    elif not defined:
                        b.stop(pc, "unproved stack initialization")
                    elif initialized.get(whole) is not None:
                        # A recovered pointer may never rely on an old spill.
                        b.stop(pc, "clobbered stack pointer")
                    else:
                        unique = slot == dst and stores[slot] == 1
                        initialized[(ptr.root, ptr.path)] = val if unique and not ptr.path else None
                        b.events.append((pc, "initialize", ptr.root))
                else:
                    demand(pc, STORE if defined else WRITE, ptr)
                    if src == -2:
                        b.stop(pc, "undefined store")
            elif op in ("ret", "ret_safe"):
                src = node[1]
                ptr = ref(src)
                if v7 and src in constructors:
                    b.direct_returns.append(dict(at=pc, constructor=src, **constructors[src]))
                    returns.append("record")
                elif (schema >= 10 and result[1] == "struct" and result_types and
                      b.instantiations.get(src) in ("aggregate", "record", "forwarded") and
                      result_types.get(tab[src][1]) == result):
                    # This exit returns the call itself. A later load,
                    # projection or cast needs its own separate proof.
                    b.relay_exits.append((pc, src, tab[src][1], b.instantiations[src]))
                    returns.append("forwarded")
                elif scalar_result and valid(src):
                    returns.append("scalar")
                elif (ptr and ptr.root >= 0 and ptr.ty == result and
                      not any(isinstance(k, tuple) and k[0] in ("slice", "bounded", "span", "fixed") for k in ptr.path)):
                    # A static projection of a formal can be renamed into
                    # the caller. Never export a private address or a path
                    # containing a callee-local SSA index.
                    returns.append(ptr)
                elif tagged_result and (valid(src) or (result[1] == "error_union" and src == -1 and
                                                       len(node) == 3 and isinstance(node[2], str) and node[2])):
                    returns.append("tagged")
                    b.tagged_returns.append((pc, src, node[2] if src == -1 else None))
                else:
                    returns.append(None)
            elif op in ("load", "ret_load"):
                view = ref(node[1])
                readable = demand(pc, READ, view)
                if op == "ret_load":
                    returns.append("scalar" if readable and scalar_result and view.ty[2] == result[0] else None)
                elif readable:
                    ty = kind(node[2])
                    if view in installed and installed[view][4] == ty:
                        loaded_functions[pc] = (installed[view], view)
                    if ty[0] != view.ty[2]:
                        b.stop(pc, "load type mismatch")
                    values.add(pc)
                    if ty in words:
                        unsigned.add(pc)
                    if view.root < 0 and view.path == ("ptr_slice_len_ptr",) and ty == (15, "int"):
                        saved = initialized.get((view.root, ()))
                        if saved and saved.ty[1] == "slice" and not saved.ty[4]:
                            lengths[pc] = saved
                    if view.root < 0 and not view.path:
                        saved = initialized[(view.root, ())]
                        if saved and saved.ty == ty:
                            origins[pc] = saved
            elif op == "ptr_cast" and b.context and pc == b.context["at"]:
                # This access belongs to the recovered object. The typed
                # premise is additional to a defined opaque representation.
                p = b.context["position"]
                src = ref(node[1])
                if src != Origin(p, params[p]):
                    b.stop(pc, "missing context argument")
                else:
                    obj = Origin(p, b.context["object"], ("context",))
                    if demand(pc, READ, obj):
                        origins[pc] = obj
                        values.add(pc)
            elif op == "ptr_cast" and b.enclosing and pc == b.enclosing["cast"]:
                # The additional alignment is supplied by the live parent,
                # never by a pointer permission on the field in isolation.
                if ref(node[1]) == Origin(b.enclosing["position"], b.enclosing["field"]):
                    values.add(pc)
                else:
                    b.stop(pc, "missing field argument")
            elif op == "field_parent_ptr" and b.enclosing and pc == b.enclosing["at"]:
                # The parameter must denote a specific field of a live
                # parent. All incoming edges must justify the larger region.
                p = b.enclosing["position"]
                guard = b.enclosing.get("guard")
                ptr = ref(guard["block"] if guard else b.enclosing["source"])
                expected = Origin(p, b.enclosing["field"])
                if ptr != expected or not demand(pc, READ, ptr):
                    b.stop(pc, "missing enclosing object")
                else:
                    origins[pc] = Origin(p, kind(node[2]), ("parent",))
                    values.add(pc)
            elif op == "field_parent_ptr" and (pair := access_parent.cancellation(tab, layouts, pc)):
                ptr = ref(pair["base"])
                field_ptr = ref(node[1])
                layout, parent, child = layouts[node[1]]
                if (not ptr or ptr.ty != parent or ptr.root < 0 or
                        field_ptr != ptr.project(child, layout[2]) or not demand(pc, READ, ptr)):
                    b.stop(pc, "unproved enclosing origin")
                else:
                    b.cancellations[pc] = pair
                    origins[pc] = Origin(ptr.root, kind(node[2]), ptr.path)
                    values.add(pc)
            elif op in FIELDS:
                ptr, ty = ref(node[1]), kind(node[2])
                aligned = pc in layouts and ptr and layouts[pc][1:] == (ptr.ty, ty)
                if ptr and single(ptr.ty) and not ptr.ty[4] and (single(ty) or aligned) and not ty[4]:
                    if op == "struct_field_ptr":
                        key = node[3]
                        require(integer(key), "bad field")
                    elif op.startswith("struct_field_ptr_index_"):
                        key = int(op[-1])
                    else:
                        key = op
                    origins[pc] = ptr.project(ty, key)
                    values.add(pc)
                else:
                    b.stop(pc, "unknown field base")
            elif op in ("ptr_cast", "bit_cast"):
                ptr, ty = ref(node[1]), kind(node[2])
                if ptr and region(ty) and ptr.ty[1:3] == ty[1:3] and ptr.ty[4] == ty[4] and (
                        not ptr.ty[3] or ty[3]):
                    origins[pc] = Origin(ptr.root, ty, ptr.path)
                    values.add(pc)
                elif (v7 and op == "ptr_cast" and ptr and region(ty) and region(ptr.ty)
                      and not ptr.ty[4] and ty[4] and ptr.ty[1:4] == ty[1:4]):
                    # Wrapping a non-null representation alone supplies
                    # no permission to use it after a join or return.
                    values.add(pc)
                elif (v9 and widen and op == "ptr_cast" and pc == widen[0] and node[1] == widen[1]
                      and valid(node[1]) and node[1] >= 0 and tab[node[1]][0] == "unwrap_errunion_payload"
                      and len(ty) == 6 and (old := kind(tab[node[1]][2]))[1:] == ("slice", ty[2], False, False, True)
                      and ty[1:] == ("slice", old[2], True, False, True)):
                    # Only within a separately checked conditional return.
                    # Widening the representation grants no access.
                    values.add(pc)
                elif op == "bit_cast" and ty in words and node[1] in unsigned:
                    unsigned.add(pc)
                    values.add(pc)
                    equal_word[pc] = equal_word.get(node[1], node[1])
                elif (schema >= 13 and op == "ptr_cast" and ptr and not b.enclosing and
                      order+1 < len(seq) and (witness := access_context.erasure(
                          tab, positions, params, pc, seq[order+1])) and
                      ptr == Origin(witness["root"], witness["object"])):
                    # An erased pointer carries no usable origin except
                    # as the actual of this single direct call.
                    erased[seq[order+1]] = witness
                    values.add(pc)
                elif len(ty) == 6:
                    b.stop(pc, "pointer reinterpretation")
            elif op == "optional_payload":
                ptr, ty = ref(node[1]), kind(node[2])
                if len(ty) == 6:
                    if (ptr and ptr.ty[4] and node[1] in nonnull and region(ty) and ptr.ty[1] == ty[1] and
                            not ty[4] and ptr.ty[2:4] == ty[2:4]):
                        origins[pc] = Origin(ptr.root, ty, ptr.path)
                        values.add(pc)
                    elif not payload(pc, node[1], "optional", True, bounded):
                        b.stop(pc, "unguarded optional pointer")
                else:
                    payload(pc, node[1], "optional", True, bounded)
            elif v7 and op in {"unwrap_errunion_payload", "unwrap_errunion_err"}:
                ref(node[1])
                payload(pc, node[1], "error_union", op == "unwrap_errunion_payload", bounded)
            elif op == "array_to_slice":
                ptr, ty = ref(node[1]), kind(node[2])
                if (ptr and single(ptr.ty) and not ptr.ty[4] and region(ty) and ty[1] == "slice"
                        and not ty[4] and (not ptr.ty[3] or ty[3])):
                    # AIR determines the full static array extent. The view
                    # carries the same region, including its initialization.
                    origins[pc] = Origin(ptr.root, ty, ptr.path)
                    values.add(pc)
                else:
                    b.stop(pc, "unknown array extent")
            elif op == "slice_len":
                ptr = ref(node[1])
                if ptr and ptr.ty[1] == "slice" and not ptr.ty[4]:
                    lengths[pc] = ptr
                    unsigned.add(pc)
                    values.add(pc)
            elif op == "ptr_add":
                ptr, ty = ref(node[1]), kind(node[3])
                if (ptr and ptr.ty == ty and ty[1] == "many" and not ty[4]
                        and literal(node[2]) == 0 and counted(params, ptr.root)):
                    origins[pc] = ptr
                    values.add(pc)
                else:
                    b.stop(pc, "unproved pointer displacement")
            elif op == "slice":
                ptr, n, ty = ref(node[1]), node[2], kind(node[3])
                ref(n)
                if (ptr and ptr.ty[1] == "many" and not ptr.ty[4] and counted(params, ptr.root)
                        and count_arg(n) == ptr.root + 1 and region(ty) and ty[1] == "slice"
                        and not ty[4] and ty[2] == ptr.ty[2] and (not ptr.ty[3] or ty[3])):
                    # Creating the slice already needs a span. Requiring a
                    # readable span is conservative even for a write-only view.
                    if demand(pc, READ, ptr, span=True):
                        origins[pc] = ptr.project(ty, ("span", ptr.root + 1))
                        values.add(pc)
                else:
                    b.stop(pc, "unproved slice extent")
            elif op in ("ptr_elem_ptr", "ptr_elem_val") and ref(node[1]) and ref(node[1]).ty[1] == "many":
                ptr = ref(node[1])
                ref(node[2])
                idx = equal_word.get(node[2], node[2])
                if fixed_span(b, ptr.root):
                    # The literal determines a minimum prefix at the formal.
                    # Never turn an unknown index into an assumed full span.
                    position = literal(idx)
                    if (ptr.path or ptr.ty[4] or position is None or position >= 2**64 - 1):
                        b.stop(pc, "unproved fixed-span index")
                    elif demand(pc, READ, ptr, span=True, minimum=position+1):
                        if op == "ptr_elem_val":
                            values.add(pc)
                        else:
                            ty = kind(node[3])
                            if single(ty) and not ty[4] and ty[2] == ptr.ty[2] and (not ptr.ty[3] or ty[3]):
                                origins[pc] = ptr.project(ty, ("fixed", position))
                                values.add(pc)
                            else:
                                b.stop(pc, "unknown fixed-span result")
                    continue
                guard = count_guard(ptr, idx, bounded)
                if not valid(idx) or idx == -3 or guard is None or ptr.ty[4]:
                    b.stop(pc, "unproved counted index")
                elif op == "ptr_elem_val":
                    if demand(pc, READ, ptr, span=True):
                        values.add(pc)
                        b.bounds.append((pc, "guard", idx, guard))
                else:
                    ty = kind(node[3])
                    if single(ty) and not ty[4] and ty[2] == ptr.ty[2] and (not ptr.ty[3] or ty[3]):
                        demand(pc, READ, ptr, span=True)
                        origins[pc] = ptr.project(ty, ("bounded", idx))
                        values.add(pc)
                        b.bounds.append((pc, "guard", idx, guard))
                    else:
                        b.stop(pc, "unknown counted result")
            elif op == "ptr_elem_ptr":
                ptr, ty, size = ref(node[1]), kind(node[3]), node[4]
                limit = subscript(pc, node[2], size, node[5] if extended else None, bounded)
                if (ptr and single(ptr.ty) and not ptr.ty[4] and single(ty) and not ty[4]
                        and limit and (not ptr.ty[3] or ty[3])):
                    how, bound = limit
                    token = bound if how == "array" else node[2]
                    origins[pc] = ptr.project(ty, (how, token))
                    values.add(pc)
                    b.bounds.append((pc, how, bound, size))
                else:
                    b.stop(pc, "unproved array or pointer index")
            elif extended and op == "array_elem_val":
                ref(node[1])
                limit = subscript(pc, node[2], node[3], node[4], bounded)
                if not limit or not valid(node[1]):
                    b.stop(pc, "unproved array value or index")
                else:
                    b.bounds.append((pc, *limit, node[3]))
                    values.add(pc)
            elif v4 and op in {"add_with_overflow", "sub_with_overflow", "mul_with_overflow", "shl_with_overflow"}:
                # Both the wrapped value and the overflow bit are defined.
                # This establishes no bound on the mathematical result.
                _, x, y, ty = node
                ref(x)
                ref(y)
                if kind(ty)[1] == "int" and valid(x) and valid(y):
                    values.add(pc)
            elif v4 and op == "ret_addr":
                # The target supplies an opaque register value. This neither
                # grants access to the return slot nor recovers an origin.
                values.add(pc)
            elif extended and op == "aggregate_init":
                require(isinstance(node[1], list), "invalid aggregate payload")
                for src in node[1]:
                    ref(src)
                if all(valid(src) for src in node[1]):
                    values.add(pc)
                # Field-specific empty-view evidence is used only at a
                # direct return of this exact struct. It never upgrades
                # other opaque constants or establishes an address origin.
                if v7 and result[1] == "struct" and kind(node[2]) == result and 0 < len(node[1]) <= 64:
                    empty = {}
                    for pos, pointer, child, count in node[3]:
                        require(all(integer(n) and n < 2**64 for n in (pos, pointer, child, count)) and
                                pos < len(node[1]) and pos not in empty and node[1][pos] == -1 and
                                count == 0, "invalid empty view")
                        empty[pos] = (pointer, child, count)
                    if all(valid(src) or pos in empty for pos, src in enumerate(node[1])):
                        constructors[pc] = dict(type=result[0], arity=len(node[1]),
                            operands=[(i, v) for i, v in enumerate(node[1]) if i not in empty],
                            emptyViews=[(i, *val) for i, val in sorted(empty.items())])
                        if v9:
                            nulls = {}
                            for pos, typ in node[4]:
                                require(integer(pos) and pos < len(node[1]) and integer(typ) and
                                        node[1][pos] == -3 and pos not in nulls, "invalid null initializer")
                                nulls[pos] = typ
                            if nulls:
                                constructors[pc]["nullFields"] = sorted(nulls.items())
            elif schema >= 10 and op == "tag_name" and len(node) > 1:
                # Only a valid exhaustive enum can select static storage.
                # A defined descriptor is never itself a readable region.
                ref(node[1])
                if (node[1] in values and result == access_text.POINTER and
                        access_text.named(tab, node, b.choices)):
                    values.add(pc)
                else:
                    b.stop(pc, "unproved enum name")
            elif v7 and op in {"error_cast", "get_union_tag"}:
                ref(node[1])
                if valid(node[1]):
                    values.add(pc)
            elif extended and op == "union_init":
                ref(node[1])
                require(integer(node[2]), "invalid union field")
                if valid(node[1]):
                    values.add(pc)
            elif extended and op == "agg_field_val":
                ref(node[1])
                require(integer(node[2]) and type(node[3]) is bool, "invalid value field")
                if node[3] and valid(node[1]):
                    values.add(pc)
            elif extended and op == "wrap_optional":
                ptr, ty = ref(node[1]), kind(node[2])
                if valid(node[1]):
                    values.add(pc)
                    if ptr and region(ty) and ty[4] and not ptr.ty[4] and ptr.ty[1:4] == ty[1:4]:
                        origins[pc] = Origin(ptr.root, ty, ptr.path)
            elif extended and op in UNARY:
                ref(node[1])
                if valid(node[1]):
                    values.add(pc)
                    if op == "int_cast" and kind(node[2]) in words:
                        unsigned.add(pc)
                        if node[1] in unsigned:
                            equal_word[pc] = equal_word.get(node[1], node[1])
            elif v6 and op == "slice_elem_val" and node[3] is not None:
                ref(node[1])
                table = node[3]
                require(node[1] == -1 and len(node) == 5 and isinstance(table, list) and len(table) == 6
                        and all(integer(i) and i < 2**64 for i in table), "invalid constant table")
                _, _, size, capacity, stride, width = table
                require(0 < size <= capacity <= 65536 and 0 < stride*capacity <= width, "invalid table layout")
                limit = subscript(pc, node[2], size, node[4], bounded)
                if limit:
                    b.static_tables[pc] = table
                    b.bounds.append((pc, *limit, size))
                    values.add(pc)
                else:
                    b.stop(pc, "unproved constant table index")
            elif op in {"slice_elem_ptr", "slice_elem_val"}:
                ptr, index = ref(node[1]), node[2]
                ref(index)
                index = equal_word.get(index, index)
                # An unknown or undefined constant must not compare equal to
                # another reference encoded with the same placeholder.
                if (not ptr or ptr.ty[1] != "slice" or ptr.ty[4] or not valid(index)
                        or index == -3 or (ptr, index) not in bounded):
                    b.stop(pc, "unproved slice index")
                elif op == "slice_elem_val":
                    if demand(pc, READ, ptr, span=True):
                        b.bounds.append((pc, "guard", index, bounded[ptr, index]))
                        values.add(pc)
                else:
                    ty = kind(node[3])
                    if single(ty) and not ty[4] and ty[2] == ptr.ty[2] and (not ptr.ty[3] or ty[3]):
                        origins[pc] = ptr.project(ty, ("slice", index))
                        values.add(pc)
                        b.bounds.append((pc, "guard", index, bounded[ptr, index]))
                    else:
                        b.stop(pc, "unknown slice result")
            elif v6 and op in {"div_trunc", "div_floor", "mod", "rem"}:
                _, x, y = node
                ref(x)
                ref(y)
                divisor = literal(y)
                if x in unsigned and valid(x) and divisor is not None and 0 < divisor < 2**64:
                    unsigned.add(pc)
                    values.add(pc)
                    how = "remainder" if op in {"mod", "rem"} else "quotient"
                    reductions[pc] = (how, equal_word.get(x, x), divisor)
            elif op in BINARY and (extended or len(node) == 3):
                ref(node[1])
                ref(node[2])
                if valid(node[1]) and valid(node[2]):
                    values.add(pc)
                    # Same-type integer AIR arithmetic preserves the word
                    # type, but creates a fresh value. Never reuse either
                    # operand's bounds for that value.
                    if (v7 and op in {"add", "add_wrap", "sub", "sub_wrap", "mul", "mul_wrap",
                                      "min", "max", "bit_and", "bit_or", "xor"} and
                            (node[1] in unsigned or node[2] in unsigned)):
                        unsigned.add(pc)
                    if op == "sub" and literal(node[2]) == 0 and node[1] in unsigned:
                        unsigned.add(pc)
                        equal_word[pc] = equal_word.get(node[1], node[1])
            elif op in CALL:
                target, argv, callee = node[1:]
                require((target is None or integer(target)) and isinstance(argv, list), "invalid call edge")
                if op == "call_always_tail":
                    b.stop(pc, "forced tail call")
                if target is None and callee in loaded_functions and not b.barrier:
                    (store, pointer, fn_id, sig, _, _), view = loaded_functions[callee]
                    if dispatch_site(r, store, callee, pc) == (view.root, view.path[0], view.path[0]):
                        target = fn_id
                        b.dispatch[pc] = dict(store=store, load=callee, pointer=pointer, signature=sig,
                                              root=view.root, field=view.path[0], target=target)
                    else:
                        b.stop(pc, "unproved callback slot")
                elif target is None:
                    b.stop(pc, "indirect or foreign call")
                else:
                    require(callee == -1, "conflicting direct call")
                # Materialize a private read capability only after the
                # dominating initialization, never retroactively.
                actual = tuple(ref(arg) for arg in argv)
                # Every formal starts with a defined by-value representation.
                # Retain that premise across calls, even if a parameter has
                # no memory demand. Includes SSA scalars and aggregate spills.
                for p, arg in enumerate(argv):
                    if not valid(arg) and (pc, p) not in b.immutable and p not in b.struct_args.get(pc, ()):
                        if schema >= 14 and arg == -1 and node[1] is not None:
                            b.missing_args.append((pc, node[1], p))
                        b.stop(pc, f"unproved by-value argument {p}")
                b.calls.append(Edge(pc, target, tuple(
                    b.immutable[pc, p][0] if (pc, p) in b.immutable else
                    ptr if ptr and (ptr.root >= 0 or ready(ptr)) else None
                    for p, ptr in enumerate(actual)), tuple(count_arg(k) for k in argv),
                    tuple(count_floor(ptr, bounded) for ptr in actual) if bounded else ()))
                if pc in erased:
                    edge = b.calls[-1]
                    edge.erasure = erased[pc]
                    p = edge.erasure["position"]
                    obj = Origin(edge.erasure["root"], edge.erasure["opaque"], ("erased",))
                    edge.actual = edge.actual[:p] + (obj,) + edge.actual[p+1:]
                if results and target in results and not b.inverses and not b.context and pc not in erased:
                    b.context = access_context.forwarding(r, positions, params, pc, results[target][1])
                if layouts:
                    b.calls[-1].projections = access_parent.projections(tab, layouts, argv, actual, origins)
                if v7 and before_loop and not b.barrier and writers and target in writers:
                    # The call must immediately follow allocation and the
                    # undefined declaration. There is no intervening alias,
                    # escape, access or previous pointer fact to invalidate.
                    p, ty, store = writers[target]
                    arg = actual[p] if p < len(actual) else None
                    fresh = b.fresh.get(arg.root) if arg else None
                    if (fresh and fresh[1] == previous and argv[p] == fresh[0] and argv.count(argv[p]) == 1
                            and arg.ty[0] == fresh[2] == ty and not arg.path and not ready(arg)):
                        edge = b.calls[-1]
                        edge.actual = edge.actual[:p] + (arg,) + edge.actual[p+1:]
                        edge.output = (p, arg.root, ty, store)
                        initialized[(arg.root, ())] = None
                        b.events.append((pc, "initialize-call", arg.root))
                if (b.static_extents and op in DIRECT_CALLS and target is not None and
                        all(i not in (-1, -2) for i in argv) and any(literal(i) is not None for i in argv)):
                    b.calls[-1].literals = tuple(map(literal, argv))
                if pc in b.scalar_sites and b.barrier is None:
                    # Only this invocation has a checked control path. No
                    # numerical return value or pointer authority escapes.
                    values.add(pc)
                    if b.scalar_sites[pc]["resultKind"] != "void":
                        b.instantiations[pc] = "specialized"
                elif results and target in results and b.barrier is None:
                    signature, post = results[target]
                    edge = b.calls[-1]
                    if post in ("scalar", "aggregate", "record", "tagged", "static-z", "forwarded"):
                        # A constructed result supplies a defined representation,
                        # never the right to dereference an embedded pointer.
                        values.add(pc)
                        b.instantiations[pc] = post
                    else:
                        p = post.root
                        base = edge.actual[p] if p < len(edge.actual) else None
                        if base and base.ty == signature[p] and (pc, p) not in b.immutable:
                            origins[pc] = Origin(base.root, post.ty, base.path + post.path)
                            values.add(pc)
                            b.instantiations[pc] = origins[pc]
                if before_loop and not b.barrier:
                    b.prefix.append((b.calls[-1], dict(b.local), len(b.events), len(b.bounds)))
                    if b.choices:
                        b.choice_cutoffs[pc] = len(b.choices)
            elif op == "br":
                target = node[1]
                require(integer(target) and target in enclosing, "bad break destination")
                exits.setdefault(target, []).append(ref(node[2]))
                if before_loop and not b.barrier:
                    continuing.setdefault(target, []).append(
                        (nonnull, bounded, dict(initialized), (pc, node[2]) if valid(node[2]) else None))
            elif op in CONTAINERS:
                saved_slots = initialized.copy()
                outer_slots = live_slots.copy()
                for arm, branch in enumerate(children(node)):
                    guards, facts = nonnull, bounded
                    if v7 and op in {"try", "try_cold"}:
                        ref(node[2])
                        facts = {**bounded, (("variant", "error_union", False), node[2]): (pc, op, False)}
                    if op == "cond_br":
                        cond = node[1]
                        ref(cond)
                        test = tab[cond] if cond >= 0 else []
                        if test and test[0] == ("is_non_null" if arm == 0 else "is_null"):
                            guards = nonnull | {test[1]}
                        if v7 and test and test[0] in {"is_null", "is_non_null", "is_err", "is_non_err"}:
                            variant = "optional" if test[0].endswith("null") else "error_union"
                            present = (test[0] in {"is_non_err", "is_non_null"}) == (arm == 0)
                            facts = {**bounded, (("variant", variant, present), test[1]): (cond, test[0], arm == 0)}
                        if test and test[0].startswith("cmp_"):
                            cmp, x, y = test
                            x, y = equal_word.get(x, x), equal_word.get(y, y)
                            if arm == 1:
                                cmp = {"cmp_lt": "cmp_gte", "cmp_gte": "cmp_lt",
                                       "cmp_gt": "cmp_lte", "cmp_lte": "cmp_gt",
                                       "cmp_eq": "cmp_neq", "cmp_neq": "cmp_eq"}.get(cmp)
                            if v6 and cmp in {"cmp_lt", "cmp_lte", "cmp_gt", "cmp_gte"}:
                                low, high = (y, x) if cmp in {"cmp_gt", "cmp_gte"} else (x, y)
                                end = literal(high)
                                if low in unsigned and end is not None and end < 2**64:
                                    strict = cmp in {"cmp_lt", "cmp_gt"}
                                    upper = end - int(strict)
                                    if upper >= 0:
                                        facts = {**facts, (("ceiling", upper, strict, end), low): cond}
                            if cmp == "cmp_gt" or (cmp == "cmp_neq" and literal(y) == 0):
                                x, y = y, x
                            if cmp in {"cmp_lt", "cmp_gt"} or (cmp == "cmp_neq" and literal(x) == 0):
                                if y in lengths:
                                    facts = {**bounded, (lengths[y], x): cond}
                                elif count_arg(y) is not None:
                                    facts = {**bounded, (("count", count_arg(y)), x): cond}
                    walk(branch, guards, enclosing | {pc} if op == "block" else enclosing, facts)
                    # A store on only one branch cannot supply a later load.
                    initialized.clear()
                    initialized.update(saved_slots)
                    live_slots.intersection_update(outer_slots)
                if v7 and op in {"try", "try_cold"} and ends(node[1]):
                    success = {(("variant", "error_union", True), node[2]): (pc, op, True)}
                    payload(pc, node[2], "error_union", True, success)
                options = exits.pop(pc, ())
                paths = continuing.pop(pc, ())
                if (paths and len(paths) == len(options) and before_loop and not b.barrier
                        and op == "block" and ends(node[1])):
                    # Return arms never reach this point. A fact must hold
                    # on every arm which actually continues past the block.
                    if v7 and len(paths) <= 64 and all(x[3] for x in paths):
                        incoming = sorted(x[3] for x in paths)
                        if incoming == branches.get(pc) and any(v != -3 for _, v in incoming):
                            b.choices.append(("join", pc, incoming, branches[pc]))
                            values.add(pc)
                    nonnull = set.intersection(*(x[0] for x in paths))
                    bounded = {k: v for k, v in paths[0][1].items()
                               if all(arm[1].get(k) == v for arm in paths)}
                    for key, value in paths[0][2].items():
                        if (key[0] in outer_slots and all(key in arm[2] and arm[2][key] == value for arm in paths)
                                and (not value or value.root >= 0 or value.root in outer_slots)):
                            initialized[key] = value
                if options and options[0] and all(x == options[0] for x in options):
                    if options[0].root < 0 and options[0].root not in live_slots:
                        b.stop(pc, "escaping block slot")
                    origins[pc] = options[0]
                    values.add(pc)
            elif op not in SCALAR:
                b.stop(pc, op)
    walk(main, set(), set(), {})
    if selected is not None:
        require(selected == seen, "incomplete predecessor traversal")
        b.calls.sort(key=lambda e: e.pc)
        b.instructions = len(seen)
        return b  # A projection can never produce a return summary.
    require(len(seen) == sum(v is not None and v != ["opaque_call"] for v in tab), "incomplete AIR traversal")
    if (b.barrier is None and b.relay_exits and len(returns) <= 64 and
            all(v in ("record", "forwarded") for v in returns)):
        normal = [(pc, n[1]) for pc, n in enumerate(tab) if n and n[0] in ("ret", "ret_safe", "ret_load")]
        covered = [(pc, src) for pc, src, _, _ in b.relay_exits]
        covered.extend((row["at"], row["constructor"]) for row in b.direct_returns)
        if normal == sorted(covered):
            b.post = "forwarded"
    elif (not b.relay_exits and b.barrier is None and returns and returns[0] and
          all(v == returns[0] for v in returns)):
        b.post = returns[0]
        if b.post == "record":
            # Enumerate the raw table independently of the structured
            # traversal so a return can never disappear from a summary.
            b.direct_exits = tuple((pc, n[1]) for pc, n in enumerate(tab)
                                   if n and n[0] in ("ret", "ret_safe", "ret_load"))
            require(b.direct_exits == tuple(sorted((r["at"], r["constructor"]) for r in b.direct_returns)),
                    "missing direct return")
        if b.post == "tagged":
            exits = [(pc, n[1]) for pc, n in enumerate(tab) if n and n[0] in ("ret", "ret_safe", "ret_load")]
            if len(exits) > 64 or exits != sorted((pc, v) for pc, v, _ in b.tagged_returns):
                b.post = None
            else:
                b.tag_exits = tuple(exits)
    if schema >= 10 and result == access_text.POINTER and b.barrier is None:
        if access_text.exits(r, b) is not None:
            b.post = "static-z"
        elif any(n and n[0] == "tag_name" for n in tab):
            b.stop(main[-1], "unproved static text exits")
    if (v7 and result[1] == "void" and not b.barrier and not b.calls and len(b.events) == 1
            and tab[main[-1]][0] in ("ret", "ret_safe") and len(main) == len(seen)
            and all(tab[pc][0] not in CONTAINERS | {"br", "repeat", "ret", "ret_safe", "ret_load"}
                    for pc in main[:-1])):
        store, mode, p = b.events[0]
        # Accept only the entire pointed-to object, written exactly once
        # to the formal itself. A projected field cannot initialize it.
        if (mode == STORE and p >= 0 and single(params[p]) and not params[p][3] and not params[p][4]
                and b.local == {p: STORE} and positions.get(tab[store][1]) == p):
            b.writer = (p, params[p][0], store)
    if isinstance(b.post, Origin) and (b.enclosing or (
            ("context" in b.post.path or "erased" in b.post.path) and b.post != access_context.returned(b.context))):
        # Only the exact helper exports a recovered pointer. Independently
        # derived returns must survive later discovery of a context premise.
        b.post = None
    b.calls.sort(key=lambda e: e.pc)
    b.instructions = len(seen)
    return b
