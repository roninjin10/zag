open Zag

namespace AirProof

/-- A direct interpreter for the post-Sema scalar fragment. It does not call
    the LLVM interpreter. Instruction results extend the SSA value vector. -/
def step (values : List Nat) (inst : AirInst) : Option (List Nat) := do
  let x ← values[inst.lhs]?
  let y ← values[inst.rhs]?
  let v := match inst.op with
    | .add => x + y
    | .sub => x + 2^32 - y
    | .mul => x * y
  return values ++ [v % 2^32]

def eval (f : Air) (args : List Nat) : Option Nat := do
  guard (args.length == f.arity)
  let values ← f.body.foldlM step args
  values[f.result]?

def Agrees (f : Air) (p : Fn) (code : Text) : Prop :=
  ∀ x y : Nat, x < 2^32 → y < 2^32 →
    let sum := (x + y) % 2^32
    eval f [x,y] = some sum ∧
    run p noMemory 1 [.word x, .word y] () = .done (some (.word sum)) () ∧
    Arithmetic.decode code x y = some sum

theorem agrees : Agrees Subject.air_plus Subject.plus Subject.text_plus := by
  intro x y _ _
  refine ⟨rfl, rfl, ?_⟩
  change some ((y + x) % 2^32) = some ((x + y) % 2^32)
  rw [Nat.add_comm y x]

def SameResult (f : Air) (p : Fn) (code : Text) : Prop :=
  ∀ x y : Nat, x < 2^32 → y < 2^32 →
    ∃ v, eval f [x,y] = some v ∧ Arithmetic.decode code x y = some v ∧
      run p noMemory 1 [.word x, .word y] () = .done (some (.word v)) ()

theorem pipeline : SameResult Subject.air_pipeline Subject.pipeline Subject.text_pipeline := by
  intro x y _ _
  refine ⟨(((x+y) % 2^32) * ((x+2^32-y) % 2^32)) % 2^32, rfl, ?_, rfl⟩
  change some ((((y+x) % 2^32) * ((x+2^32-y) % 2^32)) % 2^32) = some _
  rw [Nat.add_comm y x]

end AirProof
