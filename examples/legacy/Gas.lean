open Zag
namespace Gas

def cell : Handler Nat where
  read x b i := if b == 0 && i == 0 then some (x,x) else none
  write _ b i x := if b == 0 && i == 0 then some x else none

def eval (p : Fn) (g x : Nat) : Outcome Nat :=
  run p cell 5 [.word g, .buf 0 0] x

/-- Commit the byte and gas together. Only explicit out-of-gas discards a byte. -/
def commit : Outcome Nat → Outcome Nat
  | .done (some (.word 4294967295)) _ => .done (some (.word 4294967295)) 0
  | o => o

def Committed (p q : Fn) : Prop :=
  ∀ g x : Nat, g < 2^32 → x < 256 →
    commit (eval p g x) = commit (eval q g x)

def Separated (p q : Fn) : Prop :=
  eval p 1 0 = .done (some (.word 4294967295)) 1 ∧
  eval q 1 0 = .done (some (.word 4294967295)) 0

theorem witness : Separated Subject.perOp Subject.batched := ⟨rfl,rfl⟩

theorem equivalent : Committed Subject.perOp Subject.batched := by
  intro g x _ _
  match g with
  | 0 => rfl
  | 1 => rfl
  | g+2 =>
    have two : ¬ g+2 < 2 := by omega
    apply congrArg commit
    simp [eval, run, Subject.perOp, Subject.batched, execute, List.find?, evalBlock,
      List.foldlM, step, operand, put, initial, evaluateOp, cell, two]

end Gas
