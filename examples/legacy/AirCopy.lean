open Zag
namespace AirCopy

def Agreement (a p : Fn) : Prop :=
  ∀ {S : Type} (h : Handler S) (n : Nat), n < 2^64 → ∀ (s : S),
    run a h (3*n+4) [.buf 0 0, .buf 1 0, .word n] s =
    run p h (3*n+4) [.buf 0 0, .buf 1 0, .word n] s

set_option maxHeartbeats 2500000 in
theorem loop {S : Type} (h : Handler S) (n : Nat) (bound : n < 2^64)
    (k i : Nat) (remaining : i+k = n)
    (s : S) (r c a b : Bank)
    (rn : r 2 = .word n) (ri : r 4 = .slot 4) (rs : r 5 = .slot 5) (rd : r 6 = .slot 6)
    (ci : c 4 = .word i) (cs : c 5 = .buf 1 0) (cd : c 6 = .buf 0 0)
    (an : a 2 = .word n) (ai : a 9 = .slot 9) (asrc : a 6 = .slot 6) (ad : a 3 = .slot 3)
    (bi : b 9 = .word i) (bs : b 6 = .buf 1 0) (bd : b 3 = .buf 0 0) :
    execute Subject.air_copy h (3*k+3) 13 ⟨a,b,s⟩ =
    execute Subject.copy h (3*k+3) 8 ⟨r,c,s⟩ := by
  induction k generalizing i s r c a b with
  | zero =>
    have done : ¬ i < n := by omega
    simp [execute, Subject.copy, Subject.air_copy, List.find?, evalBlock, List.foldlM, step,
          operand, put, ri, rn, ci, ai, an, bi, evaluateOp, done]
  | succ k ih =>
    have lt : i < n := by omega
    have safe : i+1 < 2^64 := by omega
    rw [show 3*(k+1)+3 = (3*k+3)+3 by omega]
    generalize fuel : 3*k+3 = budget
    cases hr : h.read s 1 i with
    | none =>
      simp [execute, Subject.copy, Subject.air_copy, List.find?, evalBlock, List.foldlM,
            step, operand, put, ri, rn, ci, rs, rd, cs, cd, ai, an, bi, asrc, ad, bs, bd,
            evaluateOp, lt, hr]
    | some val =>
      obtain ⟨v,t⟩ := val
      cases hw : h.write t 0 i v <;>
        simp [execute, Subject.copy, Subject.air_copy, List.find?, evalBlock, List.foldlM,
              step, operand, put, ri, rn, ci, rs, rd, cs, cd, ai, an, bi, asrc, ad, bs, bd,
              evaluateOp, lt, safe, hr, hw]
      rw [← fuel]
      apply ih (i+1) (by omega) <;> simp [put, rn, ri, rs, rd, cs, cd, an, ai, asrc, ad, bs, bd]

theorem agreement : Agreement Subject.air_copy Subject.copy := by
  intro S h n bound s
  let r := (initial [.buf 0 0, .buf 1 0, .word n] s).regs
  let c : Bank := fun _ => .undef
  exact loop h n bound n 0 (Nat.zero_add n) s
    (put (put (put r 4 (.slot 4)) 5 (.slot 5)) 6 (.slot 6))
    (put (put (put c 6 (.buf 0 0)) 5 (.buf 1 0)) 4 (.word 0))
    (put (put (put r 3 (.slot 3)) 6 (.slot 6)) 9 (.slot 9))
    (put (put (put c 3 (.buf 0 0)) 6 (.buf 1 0)) 9 (.word 0))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem summary : Copy.Summary Subject.air_copy := by
  intro S h n bound P next s ps
  rw [agreement h n bound s]
  exact Copy.summary h n bound P next s ps

end AirCopy
