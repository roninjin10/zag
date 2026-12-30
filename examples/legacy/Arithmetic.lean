open Zag

namespace Arithmetic

def wrap (p : Fn) : Prop :=
  ∀ a b : Nat, a < 2^32 → b < 2^32 →
    run p noMemory 1 [.word a, .word b] () = .done (some (.word ((a + b) % 2^32))) ()

theorem wrap_ok : wrap Subject.plus := by
  intro a b _ _
  rfl

/-- Small A64 leaf model. W0 and W1 are arguments. Only W0 through W17
    may be written. No memory, stack, relocations or control flow except RET X30. -/
abbrev Registers := Nat → Option Nat

def instruction (regs : Registers) (ins : Nat) : Option Registers := do
  let rd := ins % 32
  guard (rd < 18)
  let x ← regs (ins / 2^5 % 32)
  let y ← regs (ins / 2^16 % 32)
  let v ← match ins / 2^21, ins / 2^10 % 64 with
    | 0x58, 0 => some (x + y)              -- ADD Wd, Wn, Wm
    | 0x258, 0 => some (x + 2^32 - y)      -- SUB Wd, Wn, Wm
    | 0xd8, 31 => some (x * y)             -- MADD with WZR (MUL)
    | _, _ => none
  return fun r => if r == rd then some (v % 2^32) else regs r

def leafSteps (regs : Registers) : List Nat → Option Nat
  | [] => none
  | [0xd65f03c0] => regs 0
  | ins :: rest => do leafSteps (← instruction regs ins) rest

def decode (text : Text) (a b : Nat) : Option Nat :=
  leafSteps (fun i => [a,b][i]?) text.words

def leaf (p : Fn) (code : Text) : Prop :=
  ∀ a b : Nat, a < 2^32 → b < 2^32 →
    ∃ w, decode code a b = some w ∧
      run p noMemory 1 [.word a, .word b] () = .done (some (.word w)) ()

theorem leaf_ok : leaf Subject.plus Subject.text_plus := by
  intro a b ha hb
  refine ⟨_, ?_, wrap_ok a b ha hb⟩
  change some ((b + a) % 2^32) = some _
  rw [Nat.add_comm b a]

end Arithmetic
