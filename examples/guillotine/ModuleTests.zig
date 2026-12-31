//! Place beside a copy of the unmodified upstream src/ directory.
//! Import the real test blocks and their production dependencies.
test {
    _ = @import("src/stack/stack.zig");
    _ = @import("src/memory/memory.zig");
    _ = @import("src/memory/frame_memory_pool.zig");
    _ = @import("src/memory/reservation.zig");
}
