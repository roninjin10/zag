/- A separate library. Read values are irrelevant to this observation. -/
namespace Meter
open Zag

def traffic : Handler (Nat × Nat) where
  read s _ _ := some (0, (s.1 + 1, s.2))
  write s _ _ _ := some (s.1, s.2 + 1)

def Exact (p : Fn) : Prop :=
  ∀ n, n < 2^64 → run p traffic (3*n+4) [.buf 0 0, .buf 1 0, .word n] (0,0)
    = .done none (n,n)

theorem ofSummary (p : Fn) (hp : Copy.Summary p) : Exact p := by
  intro n hn
  have result := hp traffic n hn (fun i s => s = (i,i))
    (by
      intro i s _ hs
      subst s
      exact ⟨0, (i+1,i), (i+1,i+1), rfl, rfl, rfl⟩) (0,0) rfl
  obtain ⟨u, ran, rfl⟩ := result
  exact ran

macro "count_traffic" : tactic =>
  `(tactic| (apply Meter.ofSummary; exact Copy.summary))

end Meter
