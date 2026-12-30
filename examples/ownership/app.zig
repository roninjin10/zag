// Stock Zig with no proof annotations. Every exported entry is checked.
fn borrow(x: *u8) *u8 {
    return x;
}

fn assign(out: *u8, input: *const u8) void {
    out.* = input.*;
}

fn update(out: *u8, input: *const u8, flag: bool) void {
    const loan = borrow(out);
    if (flag) {
        assign(loan, input);
    } else {
        loan.* = 0;
    }
    out.* +%= 1;
}

export fn compute(x: u8, flag: bool) u8 {
    var result: u8 = 0;
    update(&result, &x, flag);
    return result;
}

export fn main() c_int {
    return if (compute(41, true) == 42) 0 else 1;
}
