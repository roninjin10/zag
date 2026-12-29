open Zag

namespace Arithmetic

def wrap (p : Fn) : Prop :=
  ∀ a b : Nat, a < 2^32 → b < 2^32 →
    run p noMemory 1 [.word a, .word b] () = .done (some (.word ((a + b) % 2^32))) ()

theorem wrap_ok : wrap Subject.plus := by
  intro a b _ _
  rfl

/-- Experimental A64 model. Decode 32-bit ADD (unshifted register) into W0,
    followed by RET X30. Only W0 and W1 are supplied by the caller. -/
def decode (text : Text) (a b : Nat) : Option Nat := do
  let [ins, 0xd65f03c0] := text.words | none
  guard (ins / 2^21 == 0x58 && ins / 2^10 % 64 == 0 && ins % 32 == 0)
  let reg := fun (r : Nat) => [a,b][r]?
  let x ← reg (ins / 2^5 % 32)
  let y ← reg (ins / 2^16 % 32)
  return (x + y) % 2^32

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
