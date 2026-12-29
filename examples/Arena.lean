open Zag
namespace Arena

/-- A root of none points at permanent node zero. A root of some g points
    at generation g of slot one. Reusing the address cannot revive an old link. -/
structure State where
  generation : Nat
  allocated : Bool := false
  root : Option Nat := none
  parentSet : Bool := false
  violation : Bool := false
  deriving Repr, DecidableEq

def liveRoot (s : State) : Bool :=
  match s.root with
  | none => true
  | some g => s.allocated && s.parentSet && g == s.generation

def store (s : State) (i x : Nat) : Option State :=
  match i, x with
  | 0, 2 => if s.allocated then none else
      some {s with allocated := true, generation := s.generation+1, parentSet := false}
  | 0, 1 => if s.allocated then some {s with allocated := false, parentSet := false} else none
  | 1, 0 => some {s with root := none}
  | 1, 1 => some {s with root := some s.generation}
  | 2, 0 => if s.allocated then some {s with parentSet := true} else none
  | _, _ => none

def events : Handler State where
  read s b i :=
    if b != 0 then none else
    match i with
    | 0 => some (if s.allocated then 2 else 1, s)
    | 1 => some (if s.root.isSome then 1 else 0, s)
    | 2 => if s.allocated && s.parentSet then some (0,s) else none
    | _ => none
  write s b i x := do
    guard (b == 0)
    let t ← store s i x
    return {t with violation := s.violation || !liveRoot t}

def trial (p : Fn) (seed : Nat) : Outcome State :=
  run p events 1 [.buf 0 0] {generation := seed}

def finish (seed : Nat) (bad : Bool) : State :=
  {generation := seed+2, allocated := true, parentSet := true, violation := bad}

def returned : Outcome State → Option State
  | .done none s => some {s with violation := false}
  | _ => none

def SameReturn (p q : Fn) : Prop :=
  ∀ seed, returned (trial p seed) = some (finish seed false) ∧
          returned (trial q seed) = some (finish seed false)

def AlwaysLive (p : Fn) : Prop :=
  ∀ seed, trial p seed = .done none (finish seed false)

def Dangling (p : Fn) : Prop :=
  ∀ seed, trial p seed = .done none (finish seed true)

theorem live : AlwaysLive Subject.restoreFirst := by
  intro seed
  change Outcome.done none (finish seed ((!((seed+1) == (seed+1)) || false) || false || false || false))
    = Outcome.done none (finish seed false)
  simp

theorem dangling : Dangling Subject.rewindFirst := by
  intro seed
  change Outcome.done none (finish seed ((!((seed+1) == (seed+1)) || true) || false || false || false))
    = Outcome.done none (finish seed true)
  simp

theorem same : SameReturn Subject.restoreFirst Subject.rewindFirst := by
  intro seed
  rw [live seed, dangling seed]
  exact ⟨rfl,rfl⟩

end Arena
