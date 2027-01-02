"""Derive byte requests from checked multiplication across compiled calls.

This rule concerns only the request and its local recovery paths. It
never removes an indirect call or provides a heap permission. All control
blocks, operands and uses in each recognized body must match. No symbol
name, source file or interned function number selects a rule.
"""
from .access_body import integer, literal

WORD = [15, "int"]
U64 = [9, "int"]
ANY = object()


class Different(Exception):
    pass


def check(condition):
    if not condition:
        raise Different


def matches(x, y):
    if y is ANY:
        return True
    if isinstance(y, list):
        return isinstance(x, list) and len(x) == len(y) and all(map(matches, x, y))
    return type(x) is type(y) and x == y


class Sequence:
    """Consume a complete structured trace, retaining the original SSA IDs."""

    def __init__(self, table, indices):
        self.table = table
        self.it = iter(indices)

    def peek(self, tag):
        k = next(self.it, None)
        if k is None:
            return False
        from itertools import chain
        self.it = chain((k,), self.it)
        return self.table[k][0] == tag

    def take(self, *expected):
        k = next(self.it, None)
        check(k is not None and matches(self.table[k], list(expected)))
        return k

    def done(self):
        check(next(self.it, None) is None)

    def block(self):
        k = self.take("block", ANY)
        return k, Sequence(self.table, self.table[k][1])

    def branch(self, test):
        k = self.take("cond_br", test, ANY, ANY)
        self.done()
        return (Sequence(self.table, arm) for arm in self.table[k][2:])

    def spill(self, value, pointee=ANY):
        slot = self.take("alloc", [ANY, "one", pointee, False, False, True])
        self.take("store", slot, value)
        return self.take("ptr_cast", slot, [ANY, "one", self.table[slot][1][2], True, False, True])

    def field(self, ptr, ordinal, typ):
        cell = self.take("struct_field_ptr_index_" + str(ordinal), ptr, [ANY, "one", typ[0], True, False, True])
        value = self.take("load", cell, typ)
        check(self.table[cell][2][2] == self.table[value][2][0])
        return value

    def recover(self):
        self.take("ret", -1, "OutOfMemory")
        self.done()


def product(seq, result):
    x = seq.take("arg", WORD, ANY)
    y = seq.take("arg", WORD, ANY)
    pair = seq.take("mul_with_overflow", x, y, WORD)
    ptr = seq.spill(pair)
    join, arm = seq.block()
    bit = arm.field(ptr, 1, [1, "int"])
    test = arm.take("cmp_neq", bit, -4)
    error, ok = arm.branch(test)
    error.take("ret", -1, "Overflow")
    error.done()
    ok.take("br", join, -3)
    ok.done()
    low = seq.field(ptr, 0, WORD)
    value = seq.take("wrap_errunion_payload", low, result)
    seq.take("ret", value)
    seq.done()
    return dict(kind="multiply", instruction=pair, overflow=test)


def arguments(seq, allocator):
    context = seq.take("arg", allocator, ANY)
    n = seq.take("arg", WORD, ANY)
    address = seq.take("arg", WORD, ANY)
    return seq.spill(context, allocator[0]), n, address


def checked_request(seq, allocator):
    slot, count, address = arguments(seq, allocator)
    join, arm = seq.block()
    mul = arm.take("call", ANY, [ANY, count], -1)
    _, target, args, _ = seq.table[mul]
    width = literal(args[0])
    check(integer(target) and width is not None and width < 2**64)
    test = arm.take("is_non_err", mul)
    ok, error = arm.branch(test)
    value = ok.take("unwrap_errunion_payload", mul, WORD)
    ok.take("br", join, value)
    ok.done()
    error.take("unwrap_errunion_err", mul, ANY)
    error.recover()
    context = seq.take("load", slot, allocator)
    send = seq.take("call", ANY, [context, join, address], -1)
    destination = seq.table[send][1]
    check(integer(destination))
    seq.take("ret", send)
    seq.done()
    return dict(kind="checked", scale=width, multiply=target, multiplyAt=mul, bytes=destination, sendAt=send)


def dispatch(seq, allocator, result, layout):
    slot, n, address = arguments(seq, allocator)
    zero, first = seq.block()
    word = first.take("bit_cast", n, U64)
    test = first.take("cmp_eq", word, -4)
    empty, nonempty = first.branch(test)
    # No claim about the pointer or status on the zero-size return.
    empty.take("ret", -1)
    empty.done()
    nonempty.take("br", zero, -3)
    nonempty.done()

    join, arm = seq.block()
    context = arm.take("load", slot, allocator)
    pair = arm.spill(context, allocator[0])
    constant = [ANY, "one", ANY, True, False, True]
    table = arm.field(pair, 1, constant)
    function = arm.field(table, 0, constant)
    receiver = arm.field(pair, 0, [ANY, "one", 32, False, False, True])
    allocate = arm.take("call", None, [receiver, n, -3, address], function)
    present = arm.take("is_non_null", allocate)
    ok, error = arm.branch(present)
    base = ok.take("optional_payload", allocate, [ANY, "many", 2, False, False, True])
    ok.take("br", join, base)
    ok.done()
    error.recover()

    raw = seq.table[base][2]
    saved = seq.spill(join, raw[0])
    loaded = seq.take("load", saved, raw)
    start = seq.take("ptr_add", loaded, -4, raw, None, *([1] if layout else []))
    length = seq.take("sub", n, -4)
    span = seq.take("slice", start, length, [ANY, "slice", 2, False, False, True])
    seq.take("slice_len", span, WORD)
    fill = seq.take("memset", span, -2)
    aligned = seq.take("ptr_cast", join, [ANY, "many", 2, False, False, ANY])
    wrapped = seq.take("wrap_errunion_payload", aligned, result)
    seq.take("ret", wrapped)
    seq.done()
    return dict(kind="dispatch", zeroAt=test, callbackAt=allocate, nullAt=present, undefinedFillAt=fill,
                table=table, function=function, receiver=receiver)


def allocate_slice(seq, allocator, result):
    """Track the actual count to a call and a slice on its success arm."""
    owner = seq.take("arg", allocator, ANY)
    count = seq.take("arg", WORD, ANY)
    context = seq.take("load", seq.spill(owner, allocator[0]), allocator)
    address = seq.take("ret_addr")
    block, body = seq.block()
    local = body.take("load", body.spill(context, allocator[0]), allocator)
    send = body.take("call", ANY, [local, count, address], -1)
    target = seq.table[send][1]
    check(integer(target))
    unwrap = payload = body.take("try", ANY, send)
    error = Sequence(seq.table, seq.table[payload][1])
    code = error.take("unwrap_errunion_err", send, [ANY, "error_set"])
    fail = error.take("wrap_errunion_err", code, [ANY, "error_union"])
    union = seq.table[fail][2]
    error.take("br", block, fail)
    error.done()
    if body.peek("ptr_cast"):
        payload = body.take("ptr_cast", payload, [ANY, "many", ANY, False, False, ANY])
    ptr = body.spill(payload)
    whole = body.take("load", ptr, [seq.table[ptr][2][2], "many", ANY, False, False, ANY])
    ty = seq.table[whole][2]
    first = body.take("ptr_add", whole, -4, ty, None, ANY)
    stride = seq.table[first][5]
    check(integer(stride) and 0 < stride < 2**64)
    length = body.take("sub", count, -4)
    view = body.take("slice", first, length, [ANY, "slice", ty[2], False, False, ANY])
    success = body.take("wrap_errunion_payload", view, union)
    body.take("br", block, success)
    body.done()
    # The proof concerns the constructed slice before any ABI conversion.
    # Still restrict the remainder to a return, possibly via a spill.
    if seq.peek("alloc"):
        scratch = seq.take("alloc", [ANY, "one", union[0], False, False, True])
        seq.take("store_safe", scratch, block)
        coerced = seq.take("ptr_cast", scratch, [ANY, "one", result[0], False, False, True])
        block = seq.take("load", coerced, result)
    else:
        check(result == union)
    seq.take("ret", block)
    seq.done()
    return dict(kind="slice", target=target, callAt=send, tryAt=unwrap, count=count, offsetAt=first, sliceAt=view, element=ty[2], stride=stride)


def recognize(record):
    layout = record.get("schema") in {"zag.air-access.v5", "zag.air-access.v6", "zag.air-access.v7", "zag.air-access.v8"}
    if not (layout or record.get("schema") == "zag.air-access.v4") or record["varargs"]:
        return None
    params, result = record["parameters"], record["result"]
    if result[1] != "error_union":
        return None
    table, main = record["instructions"], record["body"]
    # ZIR can include comptime arguments between runtime arguments. The
    # mapping still has to be ordered, with one unique param per AIR arg.
    ids = [i for i, x in enumerate(table) if x and x[0] == "arg"]
    slots = [table[i][2] for i in ids]
    if (any(x == ["opaque_call"] for x in table) or ids != main[:len(params)]
            or not all(map(integer, slots)) or slots != sorted(set(slots))):
        return None
    try:
        if params == [WORD, WORD]:
            return product(Sequence(table, main), result)
        if layout and len(params) == 2 and params[0][1] == "struct" and params[1] == WORD:
            return allocate_slice(Sequence(table, main), params[0], result)
        if len(params) == 3 and params[0][1] == "struct" and params[1:] == [WORD, WORD]:
            try:
                return checked_request(Sequence(table, main), params[0])
            except Different:
                return dispatch(Sequence(table, main), params[0], result, layout)
    except Different:
        pass
    return None


def link(bodies, active):
    """Join the three summaries by exact compiler identity in this graph."""
    for k, b in bodies.items():
        c = b.request
        if not c or c["kind"] != "checked" or c["multiply"] not in active:
            continue
        mul = bodies[c["multiply"]]
        target = bodies.get(c["bytes"])
        if (not mul.request or mul.request["kind"] != "multiply" or not target or
                target.params != b.params or not target.request or target.request["kind"] != "dispatch"):
            continue
        yield k, dict(caller=c, product=mul.request, dispatch=target.request)


def layout_paths(bodies, requests):
    """Match a successful slice to the exact byte request supplying it."""
    for k, body in bodies.items():
        view = body.request
        if not view or view["kind"] != "slice" or view["target"] not in requests:
            continue
        target = view["target"]
        factor = requests[target]["caller"]["scale"]
        if body.params != bodies[target].params[:2] or view["stride"] != factor:
            continue
        yield k, view
