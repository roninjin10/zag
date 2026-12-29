open Zag

namespace Copy

def Summary (p : Fn) : Prop :=
  ∀ {S : Type} (h : Handler S) (n : Nat), n < 2^64 →
    ∀ (P : Nat → S → Prop),
      (∀ i s, i < n → P i s →
        ∃ v t u, h.read s 1 i = some (v,t) ∧ h.write t 0 i v = some u ∧ P (i+1) u) →
      ∀ s, P 0 s →
        ∃ u, run p h (3*n+4) [.buf 0 0, .buf 1 0, .word n] s = .done none u ∧ P n u

set_option maxHeartbeats 2000000 in
theorem loop {S : Type} (h : Handler S) (n : Nat) (bound : n < 2^64)
    (P : Nat → S → Prop)
    (next : ∀ i s, i < n → P i s →
        ∃ v t u, h.read s 1 i = some (v,t) ∧ h.write t 0 i v = some u ∧ P (i+1) u)
    (k i : Nat) (remaining : i+k = n)
    (s : S) (ps : P i s) (r c : Bank)
    (rn : r 2 = .word n) (ri : r 4 = .slot 4) (rs : r 5 = .slot 5) (rd : r 6 = .slot 6)
    (ci : c 4 = .word i) (cs : c 5 = .buf 1 0) (cd : c 6 = .buf 0 0) :
    ∃ u, execute Subject.copy h (3*k+3) 8 ⟨r,c,s⟩ = .done none u ∧ P n u := by
  induction k generalizing i s r c with
  | zero =>
    have done : ¬ i < n := by omega
    refine ⟨s, ?_, by simpa [← remaining] using ps⟩
    simp [execute, Subject.copy, List.find?, evalBlock, List.foldlM, step,
          operand, put, ri, rn, ci, evaluateOp, done]
  | succ k ih =>
    have lt : i < n := by omega
    have safe : i+1 < 2^64 := by omega
    obtain ⟨v,t,u,hr,hw,pu⟩ := next i s lt ps
    rw [show 3*(k+1)+3 = (3*k+3)+3 by omega]
    generalize fuel : 3*k+3 = budget
    simp [execute, Subject.copy, List.find?, evalBlock, List.foldlM, step,
          operand, put, ri, rn, ci, rs, rd, cs, cd, evaluateOp, lt, safe, hr, hw]
    rw [← fuel]
    apply ih (i+1) (by omega) u pu <;> simp [put, rn, ri, rs, rd, cs, cd]

theorem summary : Summary Subject.copy := by
  intro S h n bound P next s ps
  let r := (initial [.buf 0 0, .buf 1 0, .word n] s).regs
  let c : Bank := fun _ => .undef
  exact loop h n bound P next n 0 (Nat.zero_add n) s ps
    (put (put (put r 4 (.slot 4)) 5 (.slot 5)) 6 (.slot 6))
    (put (put (put c 6 (.buf 0 0)) 5 (.buf 1 0)) 4 (.word 0))
    rfl rfl rfl rfl rfl rfl rfl

end Copy

namespace Copy

abbrev Heap := Nat → Option (Fin 256)

/-- Region 1 authorizes reads. Region 0 authorizes writes. Both share the same heap. -/
def bytes (dst src n : Nat) : Handler Heap where
  read m b i := do
    guard (b == 1 && i < n)
    let x ← m (src + i)
    return (x.val, m)
  write m b i x :=
    if b = 0 ∧ i < n then
      if hx : x < 256 then some (fun a => if a = dst+i then some ⟨x,hx⟩ else m a)
      else none
    else none

def Prefix (dst src i : Nat) (before after : Heap) : Prop :=
  (∀ j, j < i → after (dst + j) = before (src + j)) ∧
  (∀ a, a < dst ∨ dst + i ≤ a → after a = before a)

def Framed (p : Fn) : Prop :=
  ∀ (dst src n : Nat) (m : Heap), n < 2^63 →
    dst + n < 2^64 → src + n < 2^64 →
    (dst + n ≤ src ∨ src + n ≤ dst) →
    (∀ j, j < n → ∃ v, m (src+j) = some v) →
    ∃ u, run p (bytes dst src n) (3*n+4) [.buf 0 0, .buf 1 0, .word n] m =
      .done none u ∧ Prefix dst src n m u

theorem framed_of (p : Fn) (hp : Summary p) : Framed p := by
  intro dst src n m bound _ _ apart initialized
  apply hp (bytes dst src n) n (by omega) (fun i s => Prefix dst src i m s)
  · intro i s hi invariant
    obtain ⟨matched, outside⟩ := invariant
    obtain ⟨v, hv⟩ := initialized i hi
    have live : s (src+i) = some v := (outside _ (by omega)).trans hv
    refine ⟨v.val, s, fun a => if a = dst+i then some v else s a, ?_, ?_, ?_, ?_⟩
    · simp [bytes, hi, live, guard]
    · simp [bytes, hi, v.isLt]
    · intro j hj
      by_cases h : j = i
      · simp [h, hv]
      · simp [h, matched j (by omega)]
    · intro a ha
      simp [show a ≠ dst+i by omega, outside a (by omega)]
  · exact ⟨by omega, fun _ _ => rfl⟩

theorem framed : Framed Subject.copy := framed_of _ summary

end Copy
