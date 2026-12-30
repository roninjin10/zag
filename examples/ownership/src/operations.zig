// Ordinary Zig. The proof module supplies the ownership contract.
pub fn transfer(dst: *u8, src: *const u8) void {
    dst.* = src.*;
}

pub fn lend(x: *u8) *u8 {
    return x;
}

pub fn finish(x: *u8) void {
    x.* = 0;
}

pub fn update(dst: *u8, src: *const u8, choice: u8) void {
    var local = choice;
    const loan = lend(dst);
    if (choice == 0) {
        transfer(loan, src);
    } else {
        transfer(loan, &local);
    }
    // The returned loan's last use is behind us on either branch.
    finish(dst);
}
