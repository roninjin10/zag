"""Guillotine frame stack pool, chunk cache and native borrow scopes.

The pool methods are consumed in full. The Evm callers have a narrower
scope: match the complete contiguous borrow/cleanup sequence, in its real
block, and exclude unaccounted uses of the pool and stack-buffer locals.
"""
from .capture import require
from .stack_regions import NEGATE, Source, tokens

EVM = "src/evm.zig"
MAX = (1 << 64) - 1
PTRS = MAX // 8
SIZE = [f"slots <= {PTRS}", f"chunks <= {PTRS}"]
LIMIT = ["maximum < 2047"]


class Depth:
    def __init__(self, raw):
        self.s = Source(EVM, raw)
        self.words = [word for word, _ in self.s.ts]
        self.scope, self.end, self.starts = [], {}, {}
        self.decls, self.claims, self.sites = {}, [], []
        groups, close = [-1], {"{": "}", "(": ")", "[": "]"}
        for i, word in enumerate(self.words):
            self.scope.append(groups[-1])
            self.starts.setdefault(word, []).append(i)
            if word in close:
                groups.append(i)
            elif word in close.values():
                require(len(groups) > 1 and close[self.words[groups[-1]]] == word,
                        f"{EVM}:{self.s.ts[i][1]}: unbalanced delimiter")
                self.end[groups.pop()] = i
        require(groups == [-1], f"{EVM}: unfinished scope")

    def find(self, pattern, parent):
        seq = [t for t, _ in tokens(pattern, "pattern")]
        hits = [i for i in self.starts.get(seq[0], ()) if self.scope[i] == parent
                and self.words[i:i+len(seq)] == seq]
        require(len(hits) == 1, f"{EVM}: expected one direct member matching {pattern!r}")
        self.s.pos = hits[0]

    def locate(self, pattern, parent):
        self.find(pattern, parent)
        self.s.take(pattern)
        return self.s.pos - 1

    def begin(self, header, parent, seek=False):
        if seek:
            self.find(header.split("(", 1)[0] + "(", parent)
        start = self.s.pos
        self.s.take(header + " {")
        index = self.words.index("fn", start, self.s.pos)
        self.name = self.words[index+1]
        require(self.scope[index] == parent and self.name not in self.decls,
                f"{EVM}: ambiguous method {self.name}")
        self.decls[self.name] = self.s.ts[index][1]
        return self.s.pos - 1

    def check(self, kind, facts, goal):
        self.claims.append((self.name, self.s.line, kind, list(facts), goal))

    def pointer(self, facts, index, count, kind):
        self.check(kind, facts, f"{index} < {count}")
        self.check(kind + "_bytes", facts + [f"base + 8 * {count} <= {MAX + 1}"],
                   f"base + 8 * ({index} + 1) <= {MAX + 1}")

    def cache(self):
        s = self.s
        tls = self.locate("const TlsStackCache = struct {", -1)
        self.find("pub const chunk_len =", tls)
        size, = s.take("pub const chunk_len = $num;")
        cap, = s.take("pub const max_chunks = $num;")
        s.take("pub const Entry = struct { words: [1025]u256 align(64), };")
        s.take("pub const Chunk = *align(64) [chunk_len]Entry;")
        self.k = int(size)
        require(0 < self.k <= 8, f"{EVM}: expected 1..8 entries per chunk")
        self.locate("""const Bucket = struct {
            chunks: [max_chunks]Chunk = undefined, count: usize = 0,
            warm_slots: ?WarmSlotsTable = null, warm_slots_min_journal_ver: u64 = 1, };""", tls)
        self.locate("threadlocal var thread_bucket: ?*Bucket = null;", tls)
        self.begin("pub fn acquireChunk() error{OutOfMemory}!Chunk", tls, seek=True)
        s.take("if (thread_bucket) |bucket| {")
        guard, = s.take("if (bucket.count $cmp 0) {")
        hit = [f"cached <= {cap}", f"cached {guard} 0"]
        step, = s.take("bucket.count -= $num;")
        self.check("cache_subtraction", hit, f"cached >= {step}")
        s.take("return bucket.chunks[bucket.count];")
        self.check("initialized_chunk", hit, f"cached - {step} < cached")
        self.check("one_taken", hit, f"(cached - {step}) + 1 == cached")
        s.take('} } const slice = try std.heap.page_allocator.alignedAlloc(Entry, .@"64", chunk_len);')
        start, = s.take("return slice[$num..chunk_len];")
        self.check("whole_chunk", [], f"{start} == 0")
        s.take("}")
        self.begin("pub fn releaseChunk(chunk: Chunk) void", tls)
        s.take("if (getOrCreateBucket()) |bucket| {")
        guard, = s.take("if (bucket.count $cmp max_chunks) {")
        space = [f"cached <= {cap}", f"cached {guard} {cap}"]
        s.take("bucket.chunks[bucket.count] = chunk;")
        self.check("cache_space", space, f"cached < {cap}")
        step, = s.take("bucket.count += $num;")
        self.check("initialized_prefix", space, f"cached + {step} == cached + 1")
        self.check("cache_bound", space, f"cached + {step} <= {cap}")
        s.take("return; } } std.heap.page_allocator.free(chunk); }")

    def pool(self):
        s = self.s
        evm = self.evm = self.locate("pub fn Evm(config: EvmConfig) type { return struct {", -1)
        self.locate("pub const Frame = @import(\"frame/frame.zig\").Frame(config.frame_config(), Self);", evm)
        self.locate("frame_stacks: FrameStackPool,", evm)
        self.locate("comptime { if (config.max_call_depth >= std.math.maxInt(u11)) {", evm)
        s.take("@compileError($str,); } }")
        self.locate("depth: u11, call_stack: [inline_call_stack_len]CallStackEntry, call_stack_overflow: ?[]CallStackEntry = null,", evm)
        self.locate("const inline_call_stack_len: usize = @min(config.max_call_depth + 1, 16);", evm)
        pool = self.pool_scope = self.locate("const FrameStackPool = struct {", evm)
        s.take("""const Buffer = Frame.StackBuffer;
            const tls_layout_compatible = TlsStackCache.supported and
                Frame.WordType == u256 and Frame.Stack.buffer_len == 1025;
            const ChunkEntry = if (tls_layout_compatible) TlsStackCache.Entry else struct {
                words: [Frame.Stack.buffer_len]Frame.WordType align(64), };
            const chunk_len = TlsStackCache.chunk_len;""")
        self.roots, = s.take("const inline_depths = $num;")
        retained, = s.take("pub const max_retained = $num;")
        require(int(retained) % self.k == 0, f"{EVM}: max_retained must be a multiple of chunk_len")
        s.take("""comptime {
                if (max_retained % chunk_len != 0) @compileError($str);
                if (@alignOf(ChunkEntry) < 64) @compileError($str);
            }
            allocator: std.mem.Allocator, chunks: std.ArrayList(*align(64) [chunk_len]ChunkEntry) = .empty,
            stacks: std.ArrayList(Buffer) = .empty, in_use: usize = 0, recent_peak: usize = 0,
            roots: ?[inline_depths]Buffer = null,""")
        self.begin("inline fn useTlsChunks(self: *const FrameStackPool) bool", pool)
        s.take("""if (comptime !tls_layout_compatible) return false;
            return self.allocator.vtable == std.heap.smp_allocator.vtable or
                self.allocator.vtable == std.heap.page_allocator.vtable; }""")
        self.begin("fn initInPlace(self: *FrameStackPool, allocator: std.mem.Allocator) void", pool)
        s.take("self.allocator = allocator; self.chunks = .empty; self.stacks = .empty;")
        initial, = s.take("self.in_use = $num;")
        self.check("empty", [], f"{initial} == 0")
        s.take("self.recent_peak = 0; self.roots = null; }")
        self.begin("fn deinit(self: *FrameStackPool) void", pool)
        s.take("if (self.useTlsChunks()) {")
        for kind, action in [("tls", "TlsStackCache.releaseChunk(chunk)"), ("heap", "self.allocator.free(chunk)")]:
            if kind == "heap":
                s.take("} else {")
            s.take(f"for (self.chunks.items) |chunk| {action};")
            body = SIZE + ["i < chunks"]
            self.pointer(body, "i", "chunks", kind + "_chunk")
            self.check(kind + "_distinct", body + ["prior < i"], "prior != i")
            self.check(kind + "_retire", body + ["issued == retired + chunks - i"],
                       "issued == retired + 1 + (chunks - (i + 1))")
        s.take("""} self.chunks.deinit(self.allocator); self.stacks.deinit(self.allocator);
            self.in_use = 0; self.recent_peak = 0; self.roots = null; }""")
        self.acquire()
        self.begin("pub fn release(self: *FrameStackPool) void", pool)
        s.take("invariant.assert(self.in_use > 0, $str);")
        self.release_step, = s.take("self.in_use -|= $num;")
        self.check("remove_last", ["depth > 0"], f"(depth - {self.release_step}) + 1 == depth")
        s.take("}")
        self.trim()
        s.take("};")

    def acquire(self):
        s, k, roots = self.s, self.k, self.roots
        self.begin("pub fn acquire(self: *FrameStackPool) error{OutOfMemory}!Buffer", self.pool_scope)
        s.take("const depth = self.in_use; if (self.roots) |roots| {")
        guard, = s.take("if (depth $cmp inline_depths) {")
        shallow = [f"depth {guard} {roots}"]
        root_step, = s.take("self.in_use = depth + $num;")
        self.check("one_root_borrow", shallow, f"depth + {root_step} == depth + 1")
        s.take("return roots[depth];")
        self.check("root_index", shallow, f"depth < {roots}")
        s.take("} }")
        s.take("const heap_index = if (self.roots != null) depth - inline_depths else depth;")
        deep = [f"depth {NEGATE[guard]} {roots}", f"depth <= slots + {roots}"]
        self.check("heap_subtraction", deep, f"depth >= {roots}")
        self.check("heap_cursor", deep, f"depth - {roots} <= slots")

        # With no roots the cursor is depth itself. Otherwise the preceding
        # subtraction proves the same bound. In both cases index counts
        # precisely the live heap prefix.
        frame = SIZE + ["idx <= slots", f"slots <= chunks * {k}"]
        grow, = s.take("if (heap_index $cmp self.stacks.items.len) {")
        extend = frame + [f"idx {grow} slots"]
        s.take("@branchHint(.unlikely);")
        s.take("const chunk_idx = heap_index / chunk_len;")
        split = extend + [f"row == idx // {k}"]
        self.check("next_position", split, "idx == slots")
        self.check("chunk_boundary", split, "row <= chunks")
        s.take("const slot_in_chunk = heap_index % chunk_len;")
        self.check("remainder_subtraction", split, f"row * {k} <= idx")
        split += [f"col == idx - row * {k}"]
        self.check("entry_index", split, f"col < {k}")
        self.check("entry_identity", split, f"row * {k} + col == idx")
        amount, = s.take("try self.stacks.ensureUnusedCapacity(self.allocator, $num);")
        self.check("stack_growth", extend, f"slots + {amount} <= {MAX}")
        self.oom("stack_table", extend)
        capacity = [f"slots + {amount} <= room", f"room <= {PTRS}"]
        guard, = s.take("if (chunk_idx $cmp self.chunks.items.len) {")
        new = split + [f"row {guard} chunks"]
        amount, = s.take("try self.chunks.ensureUnusedCapacity(self.allocator, $num);")
        self.check("chunk_growth", new, f"chunks + {amount} <= {MAX}")
        self.oom("chunk_table", new)
        space = new + [f"chunks + {amount} <= room", f"room <= {PTRS}"]
        s.take("const chunk: *align(64) [chunk_len]ChunkEntry = if (self.useTlsChunks())")
        s.take("try TlsStackCache.acquireChunk()")
        self.oom("tls_chunk", new)
        s.take("else")
        start, = s.take('(try self.allocator.alignedAlloc(ChunkEntry, .@"64", chunk_len))[$num..chunk_len];')
        self.oom("heap_chunk", new)
        self.check("whole_chunk", [], f"{start} == 0")
        s.take("self.chunks.appendAssumeCapacity(chunk);")
        self.pointer(space, "chunks", "room", "append_chunk")
        self.check("chunk_balance", ["issued == retired + chunks"], "issued + 1 == retired + (chunks + 1)")
        s.take("}")
        s.take("self.stacks.appendAssumeCapacity(&self.chunks.items[chunk_idx][slot_in_chunk].words);")
        self.pointer(extend + capacity, "slots", "room", "append_stack")
        for kind, path, count in (("new", new, "(chunks + 1)"),
                                  ("kept", split + [f"row {NEGATE[guard]} chunks"], "chunks")):
            self.pointer(path, "row", count, kind + "_backing")
            self.check(kind + "_covers_stack", path, f"slots + 1 <= {count} * {k}")
        # 1025 u256 words with 64-byte entry alignment and tail padding.
        payload = 1025 * 32
        stride = ((payload + 63) // 64) * 64
        offset = split + [f"col < {k}"]
        self.check("stack_extent", offset, f"col * {stride} + {payload} <= {k * stride}")
        self.check("same_chunk_disjoint", offset + [f"row * {k} + prior < idx"],
                   f"prior * {stride} + {payload} <= col * {stride}")
        s.take("}")
        s.take("invariant.assert(heap_index < self.stacks.items.len, $str);")
        s.take("if (heap_index + 1 > self.recent_peak) self.recent_peak = heap_index + 1;")
        self.check("peak_arithmetic", frame, f"idx + 1 <= {MAX}")
        s.take("const buffer = self.stacks.items[heap_index];")
        self.pointer(extend + capacity, "idx", "(slots + 1)", "new_stack")
        self.pointer(frame + [f"idx {NEGATE[grow]} slots"], "idx", "slots", "reused_stack")
        step, = s.take("self.in_use = depth + $num;")
        success = SIZE + ["idx < slots", "depth == idx + roots", f"roots <= {roots}"]
        self.check("one_heap_borrow", success, f"depth + {step} == depth + 1")
        self.check("borrow_depth", success, f"depth + {step} <= slots + roots")
        self.check("borrow_arithmetic", success, f"depth + {step} <= {MAX}")
        s.take("return buffer; }")

    def oom(self, kind, path):
        # Every fallible operation precedes chunk transfer, stack publication
        # and the depth increment. Capacity changes preserve table lengths.
        self.check(kind + "_oom", path + ["issued == retired + chunks"], "issued - retired == chunks")

    def trim(self):
        s, k = self.s, self.k
        self.begin("inline fn trim(self: *FrameStackPool) void", self.pool_scope)
        s.take("""if (self.in_use == 0 and self.stacks.items.len <= max_retained and
            self.chunks.items.len <= (self.stacks.items.len + chunk_len - 1) / chunk_len) {""")
        self.check("rounding", SIZE, f"slots + {k} <= {MAX}")
        s.take("self.recent_peak = 0; return; } self.trimSlow(); }")
        self.begin("noinline fn trimSlow(self: *FrameStackPool) void", self.pool_scope)
        s.take("const live_heap = if (self.roots != null) self.in_use -| inline_depths else self.in_use;")
        self.check("live_heap", ["depth <= slots + roots"], "depth - roots <= slots")
        s.take("invariant.assert(live_heap <= self.stacks.items.len, $str);")
        s.take("const keep = @max(@max(live_heap, max_retained), self.recent_peak);")
        s.take("self.recent_peak = live_heap;")
        cmp, = s.take("if (self.stacks.items.len $cmp keep) {")
        s.take("self.stacks.items.len = keep;")
        shrink = ["live <= slots", "keep >= live", f"slots {cmp} keep"]
        self.check("only_truncate", shrink, "keep <= slots")
        self.check("retain_live", shrink + ["i < live"], "i < keep")
        s.take("}")
        offset, = s.take("const used_chunks = (self.stacks.items.len + chunk_len - $num) / chunk_len;")
        self.check("rounding", SIZE, f"slots + {k} <= {MAX}")
        self.check("rounding_subtraction", SIZE, f"slots + {k} >= {offset}")
        after = SIZE + [f"slots <= chunks * {k}", f"needed == (slots + {k} - {offset}) // {k}"]
        self.check("cover_retained", after, f"slots <= needed * {k}")
        self.check("enough_chunks", after, "needed <= chunks")
        s.take("const use_tls = self.useTlsChunks();")
        guard, = s.take("while (self.chunks.items.len $cmp used_chunks) {")
        loop = after + ["needed <= chunks", f"chunks {guard} needed"]
        last, = s.take("const chunk = self.chunks.items[self.chunks.items.len - $num];")
        self.check("last_subtraction", loop, f"chunks >= {last}")
        self.pointer(loop, f"(chunks - {last})", "chunks", "trim_chunk")
        step, = s.take("self.chunks.items.len -= $num;")
        self.check("remove_tail", loop, f"(chunks - {step}) + 1 == chunks")
        self.check("retire_removed", loop, f"chunks - {last} == chunks - {step}")
        self.check("loop_progress", loop, f"chunks - {step} < chunks")
        self.check("retain_chunks", loop, f"needed <= chunks - {step}")
        self.check("indexed_invariant", loop, f"slots <= (chunks - {step}) * {k}")
        self.check("no_live_reference", loop + ["i < slots"], f"i // {k} < chunks - {last}")
        s.take("if (use_tls) { TlsStackCache.releaseChunk(chunk); } else { self.allocator.free(chunk); } }")
        s.take("invariant.assert(self.stacks.items.len <= self.chunks.items.len * chunk_len, $str,);")
        self.check("coverage_arithmetic", SIZE, f"chunks * {k} <= {MAX}")
        s.take("}")

    def call_stack(self):
        s = self.s
        self.begin("inline fn setCallStackAt(self: *Self, index: usize, entry: CallStackEntry) !void",
                   self.evm, seek=True)
        s.take("self.tracer.assert(index <= config.max_call_depth, $str);")
        cmp, = s.take("if (index $cmp inline_call_stack_len) {")
        s.take("self.call_stack[index] = entry;")
        self.check("inline_entry", [f"idx {cmp} local"], "idx < local")
        s.take("} else { @branchHint(.cold);")
        path = LIMIT + ["local <= maximum + 1", f"idx {NEGATE[cmp]} local"]
        s.take("const max_extra = (config.max_call_depth + 1) - inline_call_stack_len;")
        self.check("maximum_extra", path, "maximum + 1 - local <= 2047")
        s.take("const offset = index - inline_call_stack_len;")
        self.check("offset", path, "idx >= local")
        cmp, = s.take("if (offset $cmp max_extra) return error.CallDepthExceeded;")
        path += ["offset == idx - local", "extra == maximum + 1 - local", f"offset {NEGATE[cmp]} extra"]
        s.take("if (self.call_stack_overflow == null or offset >= self.call_stack_overflow.?.len) {")
        amount, = s.take("try self.growCallStackOverflow(offset + $num, max_extra);")
        grow = path + ["old <= offset"]
        self.check("grow_minimum", grow, f"old < offset + {amount}")
        self.check("grow_limit", grow, f"offset + {amount} <= extra")
        s.take("}")
        s.take("self.call_stack_overflow.?[offset] = entry;")
        self.check("grown_entry", grow + [f"capacity >= offset + {amount}"], "offset < capacity")
        self.check("existing_entry", path + ["offset < old"], "offset < old")
        s.take("} }")
        self.begin("noinline fn growCallStackOverflow(self: *Self, min_len: usize, max_extra: usize) !void",
                   self.evm)
        s.take("const old_len = if (self.call_stack_overflow) |overflow| overflow.len else 0;")
        seed, scale = s.take("var new_len: usize = if (old_len == 0) $num else old_len * $num;")
        pre = ["old < minimum", "minimum <= extra", "extra <= 2047"]
        for guard, expr in [("old == 0", seed), ("old != 0", f"old * {scale}")]:
            self.check("growth_positive", pre + [guard], f"{expr} > 0")
            self.check("growth_arithmetic", pre + [guard], f"{expr} <= {MAX}")
        guard, factor = s.take("while (new_len $cmp min_len) new_len *= $num;")
        loop = pre + ["candidate > 0", f"candidate <= {MAX}"]
        more = loop + [f"candidate {guard} minimum"]
        self.check("doubling", more, f"candidate * {factor} <= {MAX}")
        self.check("grow_progress", more, f"candidate * {factor} > candidate")
        self.check("grow_measure", more, f"minimum - candidate * {factor} < minimum - candidate")
        done = loop + [f"candidate {NEGATE[guard]} minimum"]
        clamp, = s.take("if (new_len $cmp max_extra) new_len = max_extra;")
        s.take("""const new_buf = if (self.call_stack_overflow) |overflow|
            self.allocator.realloc(overflow, new_len) catch return error.AllocationError
            else self.allocator.alloc(CallStackEntry, new_len) catch return error.AllocationError;""")
        s.take("@memset(new_buf[old_len..new_len], .{ .caller = self.origin, .value = 0, .is_static = false });")
        for g, new in [(clamp, "extra"), (NEGATE[clamp], "candidate")]:
            outcome = done + [f"candidate {g} extra"]
            self.check("initialize_tail", outcome, f"old <= {new}")
            self.check("growth_covers_entry", outcome, f"minimum <= {new}")
            self.check("growth_capped", outcome, f"{new} <= extra")
        s.take("self.call_stack_overflow = new_buf; }")

    def exclude(self, block, checked, sensitive):
        # The rest of an Evm body is opaque. Reject other direct uses of
        # these resources, including Zig quoted-identifier spellings.
        for i in range(block+1, self.end[block]):
            if any(lo <= i < hi for lo, hi in checked):
                continue
            token = self.words[i]
            if token.startswith('@"'):
                token = token[2:-1]
            if token == "depth":
                require(self.words[i-2:i] == ["self", "."] and self.words[i-3] != "&"
                        and (self.words[i+1] in ("}", ")", "==") or self.words[i+1:i+4] == ["+", "1", ")"]),
                        f"{EVM}:{self.s.ts[i][1]}: unsupported depth use in {self.name}")
            require(token not in sensitive and token != "@field",
                    f"{EVM}:{self.s.ts[i][1]}: unaccounted {token} in {self.name}")

    def install_roots(self, header, inner):
        s = self.s
        block = self.begin(header, self.evm, seek=True)
        if not inner:
            s.take("self.tracer.assert(self.depth == 0, $str);")
        start = s.pos
        for i in (0, 1):
            s.take(f"var root_stack{i}: [Frame.Stack.buffer_len]Frame.WordType align(64) = undefined;")
        s.take("const prev_roots = self.frame_stacks.roots;")
        s.take("self.frame_stacks.roots = .{ &root_stack0, &root_stack1 };")
        self.check("root_count", [], f"{self.roots} == 2")
        s.take("defer self.frame_stacks.roots = prev_roots;")
        self.check("root_scope_exit", ["entry == 0", "exitdepth == entry"], "exitdepth == 0")
        if inner:
            s.take("return self.inner_call(params); }")
        self.exclude(block, [(start, s.pos)], {"root_stack0", "root_stack1", "prev_roots", "frame_stacks"})

    def borrow(self, scope, variant):
        s = self.s
        self.find("self.depth +=", scope)
        start = s.pos
        require(self.words[start-1] in ("{", ";", "}"), f"{EVM}: expected a direct depth update")
        step, = s.take("self.depth += $num;")
        facts = LIMIT + ["depth <= maximum"]
        self.check("u11_depth", facts, f"depth + {step} <= 2047")
        self.check("one_frame", facts, f"depth + {step} == depth + 1")
        s.take("defer if (self.depth > 0) {")
        dec, = s.take("self.depth -= $num;")
        self.check("restored_depth", facts, f"depth + {step} - {dec} == depth")
        self.check("decrement", facts, f"depth + {step} >= {dec}")
        s.take("};")
        top = variant == "general"
        failure = {"general": "error.AllocationError", "mutable": "self.revertNestedMutable(cp, null)"}.get(
            variant, ".{ .gas_left = 0, .success = false }")
        value = "0" if variant == "static" else "value"
        if top:
            s.take("try self.setCallStackAt(self.depth - 1, CallStackEntry{ .caller = caller, .value = value, .is_static = is_static },);")
        else:
            flag = "false" if variant == "mutable" else "true"
            comma = "," if variant == "static_mutable" else ""
            s.take(f"self.setCallStackAt(self.depth - 1, .{{ .caller = caller, .value = {value}, .is_static = {flag} }}{comma})")
            s.take(f"catch |err| {{ self.failHost(err); return {failure}; }};")
        self.check("call_stack_position", facts, f"depth + {step} - 1 <= maximum")
        s.take("self.clear_return_data();")
        if top:
            s.take("const gas_cast = std.math.cast(Frame.GasType, gas) orelse return error.GasExceedsFrameCapacity;")
            s.take("const arena_allocator = self.getCallArenaAllocator();")
        s.take("const stack_buffer = self.frame_stacks.acquire() catch |err| {")
        site = dict(method=self.name, path=variant, acquire=s.line)
        s.take(f"self.failHost(err); return {failure}; }};")
        s.take("defer self.frame_stacks.release();")
        site["release"] = s.line
        # The pool depth is independent of the EVM depth, e.g. for hosted
        # entry points. Nested calls must restore the acquired prefix.
        lease = ["acquired == borrowed + 1"]
        self.check("release_nonempty", lease, "acquired > 0")
        self.check("release_restores_prefix", lease, f"acquired - {self.release_step} == borrowed")
        if top:
            s.take("const evm_ptr: *anyopaque = @ptrCast(self);")
        s.take("var inline_backing: Frame.Memory.InlineBacking = undefined; var frame: Frame = undefined;")
        if top:
            s.take("try frame.initBorrowedInPlace(stack_buffer, &inline_backing, gas_cast, caller, value, input, evm_ptr);")
        else:
            s.take(f"frame.initBorrowedInPlace(stack_buffer, &inline_backing, gas_cast, caller, {value}, input, @ptrCast(self),)")
            s.take(f"catch |err| {{ self.failHost(err); return {failure}; }};")
        address = {"general": "address", "static": "to"}.get(variant, "exec_addr")
        s.take(f"frame.contract_address = {address};")
        arena = "arena_allocator" if top else "self.getCallArenaAllocator()"
        s.take(f"defer frame.deinitBorrowedInPlace(&inline_backing, {arena});")
        site["frame_cleanup"] = s.line
        self.sites.append(site)
        return start, s.pos

    def callers(self):
        self.install_roots("noinline fn runInnerWithRootsImpl(self: *Self, params: CallParams) CallResult", True)
        self.install_roots("fn callImpl(self: *Self, params: CallParams) CallResult", False)
        sensitive = {"frame_stacks", "stack", "stack_buffer", "inline_backing", "initBorrowedInPlace",
                     "deinitBorrowedInPlace", "setCallStackAt"}
        block = self.begin("""fn execute_frame(self: *Self, code: Code, input: []const u8, gas: u64,
            address: primitives.Address, caller: primitives.Address, value: u256, is_static: bool,
            snapshot_id: Journal.SnapshotIdType,) !CallResult""", self.evm, seek=True)
        self.exclude(block, [self.borrow(block, "general")], sensitive)
        tail = """code_hash: [32]u8, code_bytes: []const u8, input: []const u8, gas: u64,
            out_buf: []u8, preloaded_prog: PreloadedJitProgram,) NestedCallOutcome"""
        block = self.begin("""pub noinline fn executeNestedStaticCodeWithProg(self: *Self,
            caller: primitives.Address, to: primitives.Address,""" + tail, self.evm, seek=True)
        self.exclude(block, [self.borrow(block, "static")], sensitive)
        block = self.begin("""fn executeNestedMutableCode(self: *Self, comptime kind: NestedMutableKind,
            caller: primitives.Address, exec_addr: primitives.Address, code_addr: primitives.Address, value: u256,"""
                           + tail, self.evm, seek=True)
        inner = self.locate("if (is_static) {", block)
        self.exclude(block, [self.borrow(inner, "static_mutable"), self.borrow(block, "mutable")], sensitive)


def analyze(raw: bytes, emit) -> dict:
    p = Depth(raw)
    p.cache()
    p.pool()
    p.call_stack()
    p.callers()
    for vc in p.claims:
        emit(*vc)
    return {
        "methods": list(p.decls),
        "declaration_lines": p.decls,
        "borrow_scopes": p.sites,
        "partial_methods": ["callImpl", "execute_frame", "executeNestedStaticCodeWithProg", "executeNestedMutableCode"],
        "external_preconditions": [
            "64-bit usize, u256 words, 1025 words per stack and 32832-byte 64-aligned chunk entries.",
            "Exclusive pool access. Each table has valid capacity. Each chunk is live and unique. Stack "
            "pointer i names entry i % chunk_len of chunk i / chunk_len. Active frames borrow a "
            "prefix, including any installed roots, in last-in first-out order. No borrows at teardown.",
            "The TLS bucket is thread-exclusive and owns its initialized prefix. The allocator and "
            "TLS choice stay stable. ArrayList, allocation and TLS initialization obey their contracts.",
            "Native frame sites enter with depth <= config.max_call_depth. Opaque operations preserve "
            "the pool and depth or balance nested leases. Frame initialization does not let a borrow "
            "escape on failure. Frame teardown ends the borrow. Root installation requires an idle pool.",
        ],
        "limits": [
            "The native callers are checked for the root or frame borrow sequence only. Other EVM "
            "statements, callbacks, frame internals, thread cleanup and native stack space remain outside.",
            "The source projection, Zig defer and allocation semantics, object layout and caller contracts "
            "are trusted. No claim of whole-function safety for partially checked callers.",
        ],
    }
