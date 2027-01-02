"""Definite initialization of fresh aggregate results built in place.

Recognize straight-line constructors. A field's byte range is useful for
bounds and disjointness, but coverage is by logical path, never by writing
the padding of its parent. The ABI supplies a fresh result slot.
"""
from .access_body import FIELDS, integer, kind, single, parameter_positions

FIELD = FIELDS - {"ptr_slice_len_ptr", "ptr_slice_ptr_ptr"}


def layouts(node, origin, path, cells):
    """Index the compiler's field tree and independently check its nesting."""
    if not isinstance(node, list) or len(node) != 3 or len(path) > 5 or len(cells) >= 65:
        return False
    ty, width, fields = node
    if not integer(ty) or not integer(width) or not width or origin + width >= 2**64:
        return False
    cells[path] = ty, origin, width
    if fields is None:
        return True
    if not isinstance(fields, list) or len(fields) > 64:
        return False
    ranges = []
    for i, item in enumerate(fields):
        if item is None:  # no runtime representation
            continue
        if not isinstance(item, list) or len(item) != 2 or not integer(item[0]):
            return False
        offset, child = item
        key = path + (i,)
        if not layouts(child, origin + offset, key, cells):
            return False
        end = offset + cells[key][2]
        if end > width:
            return False
        ranges.append((offset, end))
    ranges.sort()
    return bool(ranges) and all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:]))


def recognize(record, body):
    """Only refine a body rejected at its first hidden return slot."""
    if (record.get("schema") not in {"zag.air-access.v5", "zag.air-access.v6", "zag.air-access.v7", "zag.air-access.v8"} or body.calls or not body.barrier or
            body.barrier[1] != "ret_ptr" or record["result"][1] != "struct"):
        return
    tab, main = record["instructions"], record["body"]
    args = parameter_positions(tab, main, body.params)
    if args is None or len(main) < len(args) + 3 or body.instructions != len(main):
        return
    slot = main[len(args)]
    op = tab[slot]
    if op[0] != "ret_ptr" or len(op) != 3 or tab[main[-1]] != ["ret_load", slot]:
        return
    ptr = kind(op[1])
    cells = {}
    if (not single(ptr) or ptr[3] or ptr[4] or ptr[2] != record["result"][0] or
            not layouts(op[2], 0, (), cells) or cells[()][0] != ptr[2]):
        return
    origins = {slot: ()}
    assignments = []
    written = set()
    for pc in main[len(args)+1:-1]:
        inst = tab[pc]
        tag = inst[0]
        if tag in FIELD:
            parent = origins.get(inst[1])
            ordinal = inst[3] if tag == "struct_field_ptr" else int(tag[-1])
            if parent is None or not integer(ordinal):
                return
            path = parent + (ordinal,)
            ty = kind(inst[2])
            # Field address instructions directly project a subobject
            # with the ABI's field alignment. There is no retyping, cast,
            # packed parent or access through an incoming address.
            if (path not in cells or ty[1] != "one" or ty[3] or ty[4] or ty[2] != cells[path][0]):
                return
            origins[pc] = path
        elif tag in {"store", "store_safe"}:
            _, dst, value = inst
            path = origins.get(dst)
            if path is None or type(value) is not int or (value > -3 and value not in args):
                return
            typ, start, size = cells[path]
            if value in args and body.params[args[value]][0] != typ:
                return
            if any(path[:len(old)] == old or old[:len(path)] == path for old in written):
                return
            written.add(path)
            assignments.append([pc, start, size, path])
        else:
            return
    parents = {path[:-1] for path in cells if path}
    leaves = set(cells) - parents
    if not all(any(p[:i] in written for i in range(len(p)+1)) for p in leaves):
        return
    body.construction = dict(slot=slot, bytes=cells[()][2], leaves=sorted(leaves),
                             stores=assignments, load=main[-1])
    body.barrier = None
    body.events = [(pc, "initialize-result", -slot-1) for pc, *_ in assignments]
    body.events.append((main[-1], "read-result", -slot-1))
    body.post = "aggregate"
