
open Zag

def image (n : Nat) : List Nat :=
  let m : Copy.Heap := fun i =>
    if i < 18 then some 251 else some ⟨((i-18)*13+2)%256, Nat.mod_lt _ (by decide)⟩
  match run Subject.copy (Copy.bytes 1 18 n) (3*n+4) [.buf 0 0, .buf 1 0, .word n] m with
  | .done none u => (List.range 18).map fun i => ((u i).getD 0).val
  | _ => []

#eval show IO Unit from do
  for n in [:17] do IO.println (image n)
  let values := [0,1,255,2147483648,4294967295]
  for a in values do
    for b in values do
      match run Subject.plus noMemory 1 [.word a, .word b] () with
      | .done (some (.word x)) _ => IO.println x
      | _ => throw <| IO.userError "plus did not return a word"
