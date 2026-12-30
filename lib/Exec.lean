namespace Zag

/-- A library chooses the world, pointer identity, failures and visible effects.
    Stack slots are private. Each external block is a logical byte region. -/
structure Handler (S : Type) where
  read : S → Nat → Nat → Option (Nat × S)
  write : S → Nat → Nat → Nat → Option S

inductive Val where
  | word (value : Nat)
  | buf (base off : Nat)
  | slot (id : Nat)
  | undef
  deriving Repr, DecidableEq

abbrev Bank := Nat → Val

structure Frame (S : Type) where
  regs : Bank
  cells : Bank
  world : S

inductive Outcome (S : Type) where
  | done (value : Option Val) (world : S)
  | fault
  | timeout
  deriving Repr, DecidableEq

variable {S : Type}

def put (b : Bank) (k : Nat) (v : Val) : Bank :=
  fun i => if i == k then v else b i

def operand (b : Bank) : Operand → Val
  | .reg i => b i
  | .lit v => .word v

def evaluateOp (op : Op) (bits : Nat) (nuw : Bool) (x y : Nat) : Option Nat :=
  let m := 2 ^ bits
  let wrap := fun n => if nuw then (if n < m then some n else none) else some (n % m)
  match op with
  | .add => wrap (x + y)
  | .sub => if nuw && x < y then none else some ((x + m - y) % m)
  | .mul => wrap (x * y)
  | .lshr => if y < bits then some (x / (2 ^ y)) else none
  | .ult => some (if x < y then 1 else 0)
  | .ule => some (if x ≤ y then 1 else 0)
  | .eq => some (if x = y then 1 else 0)
  | .ne => some (if x ≠ y then 1 else 0)

def step (h : Handler S) (f : Frame S) (op : Inst) : Option (Frame S) := do
  let arg := operand f.regs
  let set := fun k v => {f with regs := put f.regs k v}
  match op with
  | .alloc d _ => return set d (.slot d)
  | .load d _ a =>
    match arg a with
    | .slot k =>
      if f.cells k == .undef then none else return set d (f.cells k)
    | .buf b i =>
      let (v, s) ← h.read f.world b i
      return {set d (.word v) with world := s}
    | _ => none
  | .store _ v a =>
    match arg a with
    | .slot k => return {f with cells := put f.cells k (arg v)}
    | .buf b i =>
      let .word x := arg v | none
      let s ← h.write f.world b i x
      return {f with world := s}
    | _ => none
  | .offset d p i =>
    let .buf b j := arg p | none
    let .word k := arg i | none
    return set d (.buf b (j+k))
  | .extend d _ a =>
    let .word x := arg a | none
    return set d (.word x)
  | .binary d op bits nuw a b =>
    let .word x := arg a | none
    let .word y := arg b | none
    let n ← evaluateOp op bits nuw x y
    return set d (.word n)

def evalBlock (h : Handler S) (f : Frame S) (b : Block) : Option (Frame S) :=
  b.body.foldlM (step h) f

def execute (p : Fn) (h : Handler S) : Nat → Nat → Frame S → Outcome S
  | 0, _, _ => .timeout
  | fuel+1, pc, f =>
    match p.blocks.find? (fun b => b.label == pc) with
    | none => .fault
    | some block =>
      match evalBlock h f block with
      | none => .fault
      | some next =>
        match block.exit with
        | .ret v => .done (v.map (operand next.regs)) next.world
        | .jump k => execute p h fuel k next
        | .branch c y n =>
          match operand next.regs c with
          | .word 1 => execute p h fuel y next
          | .word 0 => execute p h fuel n next
          | _ => .fault

def initial (args : List Val) (s : S) : Frame S :=
  ⟨fun n => args[n]?.getD .undef, fun _ => .undef, s⟩

def run (p : Fn) (h : Handler S) (fuel : Nat) (args : List Val) (s : S) : Outcome S :=
  match p.blocks with
  | [] => .fault
  | b :: _ => execute p h fuel b.label (initial args s)

def noMemory : Handler Unit := ⟨fun _ _ _ => none, fun _ _ _ _ => none⟩

end Zag

namespace Zag

/-- A library can select any observation of the final world and word.
    Faults and timeouts remain visible. The two projections expect distinct
    return kinds, checked at the point of observation. -/
def observeWord {S T : Type} (result : Outcome S) (project : Nat → S → T) : Outcome T :=
  match result with
  | .done (some (.word n)) s => .done none (project n s)
  | .timeout => .timeout
  | _ => .fault

def observeVoid {S T : Type} (result : Outcome S) (project : S → T) : Outcome T :=
  match result with
  | .done none s => .done none (project s)
  | .timeout => .timeout
  | _ => .fault

end Zag

namespace Zag

/-- Check every transition, starting each path from the same initial world.
    Zero is acceptance. A nonzero code identifies the first failed obligation. -/
def walkPath {S : Type} (step : S → FlowEvent → Nat × S)
    (finish : S → Nat) (s : S) : List FlowEvent → Nat
  | [] => finish s
  | e :: rest =>
    let r := step s e
    if r.1 = 0 then walkPath step finish r.2 rest else e.serial * 1000 + r.1

def walkFlow {S : Type} (step : S → FlowEvent → Nat × S)
    (finish : S → Nat) (init : S) (f : Flow) : Nat :=
  f.paths.foldr (fun p next =>
    let r := walkPath step finish init p
    if r = 0 then next else r) 0

end Zag
