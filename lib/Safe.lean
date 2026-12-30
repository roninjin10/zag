import Init

/- Deep semantics for Safe Zag. The certificate checks permissions, not
   allocator outcomes, loop counts or specific inputs. A buffer is a logical
   allocation (or the unique active slice of one). All bytes are initialized. -/
namespace Zag.Safe

abbrev Word := UInt64
structure Buffer where
  size : Nat
  byte : Fin size → UInt8

def blank (n : Nat) : Buffer := ⟨n, fun _ => 0⟩

def resize (b : Buffer) (n : Nat) : Buffer :=
  ⟨n, fun i => if h : i.val < b.size then b.byte ⟨i.val, h⟩ else 0⟩

theorem prefixKept (b : Buffer) (n i : Nat) (small : i < n) (old : i < b.size) :
    (resize b n).byte ⟨i, small⟩ = b.byte ⟨i, old⟩ := by simp [resize, old]

theorem suffixZero (b : Buffer) (n i : Nat) (small : i < n) (fresh : ¬ i < b.size) :
    (resize b n).byte ⟨i, small⟩ = 0 := by simp [resize, fresh]

def slice (b : Buffer) (lo hi : Nat) (h : lo ≤ hi ∧ hi ≤ b.size) : Buffer :=
  ⟨hi-lo, fun i => b.byte ⟨lo+i.val, by have := i.isLt; omega⟩⟩

-- Logical view update. A suspended owner is not accessible in the body.
def putBack (b w : Buffer) (lo hi : Nat) : Buffer :=
  ⟨b.size, fun i => if h : lo ≤ i.val ∧ i.val < hi ∧ i.val-lo < w.size
     then w.byte ⟨i.val-lo, h.2.2⟩ else b.byte i⟩

theorem outside (b w : Buffer) (lo hi : Nat) (i : Fin b.size) (away : i.val < lo ∨ hi ≤ i.val) :
    (putBack b w lo hi).byte i = b.byte i := by unfold putBack; dsimp; split <;> first | rfl | omega

structure Ref where
  slot : Nat
  token : Nat
inductive Kind | owned | mut | shared deriving DecidableEq
abbrev Env := Nat → Option (Nat × Kind)
def empty : Env := fun _ => none

def bind (e : Env) (r : Ref) (k : Kind) : Env :=
  fun i => if i = r.slot then some (r.token, k) else e i

def permits (e : Env) (r : Ref) (requested : Kind) : Bool :=
  match e r.slot with
  | none => false
  | some (t,k) => t == r.token && (k == .owned || k == requested || requested == .shared)

structure State where
  vars : Nat → Word
  heap : Nat → Option Buffer
  calls : Nat

def State.get (s : State) (i : Nat) : Buffer := (s.heap i).getD (blank 0)
def State.put (s : State) (i : Nat) (b : Option Buffer) : State :=
  { s with heap := fun j => if j = i then b else s.heap j }
def State.set (s : State) (i : Nat) (x : Word) : State :=
  { s with vars := fun j => if j = i then x else s.vars j }
def State.tick (s : State) : State := {s with calls := s.calls + 1}

inductive Bin | add | sub | mul | xor | band | bor
inductive Expr
| val (n : Nat)
| reg (i : Nat)
| len (r : Ref)
| bin (op : Bin) (a b : Expr)

def Expr.eval (s : State) : Expr → Word
  | .val n => UInt64.ofNat n
  | .reg i => s.vars i
  | .len r => UInt64.ofNat (s.get r.slot).size
  | .bin op a b =>
    let x := a.eval s
    let y := b.eval s
    match op with
    | .add => x + y | .sub => x - y | .mul => x * y
    | .xor => x ^^^ y | .band => x &&& y | .bor => x ||| y

def Expr.ok (e : Env) : Expr → Bool
  | .len r => permits e r .shared
  | .bin _ a b => a.ok e && b.ok e
  | _ => true

inductive Rel | eq | ne | lt | le | gt | ge
structure Guard where
  rel : Rel
  lhs : Expr
  rhs : Expr

def Guard.test (s : State) (g : Guard) : Bool :=
  let x := g.lhs.eval s
  let y := g.rhs.eval s
  match g.rel with
  | .eq => x == y | .ne => x != y | .lt => x < y | .le => x ≤ y
  | .gt => x > y | .ge => x ≥ y

inductive Op
| set (d : Nat) (v : Expr)
| load (d : Nat) (r : Ref) (index : Expr)
| store (r : Ref) (index v : Expr)
| grow (r : Ref) (size : Expr)

inductive Cmd
| skip
| atom (op : Op)
| seq (a b : Cmd)
| branch (g : Guard) (a b : Cmd)
| loop (g : Guard) (body : Cmd)
| localBuf (r : Ref) (size : Expr) (body : Cmd)
| loan (r : Ref) (token : Nat) (rw : Bool) (lo hi : Expr) (body : Cmd)
| move (r : Ref) (token : Nat) (body : Cmd)

def rebind (e : Env) (r : Ref) (t : Nat) (k : Kind) : Env := bind e ⟨r.slot,t⟩ k
def access (rw : Bool) : Kind := if rw then .mut else .shared
def Op.ok (e : Env) : Op → Bool
  | .set _ x => x.ok e
  | .load _ r i => permits e r .shared && i.ok e
  | .store r i v => permits e r .mut && i.ok e && v.ok e
  | .grow r n => permits e r .owned && n.ok e

def check (e : Env) : Cmd → Bool
  | .skip => true
  | .atom op => op.ok e
  | .seq a b => check e a && check e b
  | .branch g a b => g.lhs.ok e && g.rhs.ok e && check e a && check e b
  | .loop g b => g.lhs.ok e && g.rhs.ok e && check e b
  | .localBuf r n b => (e r.slot).isNone && n.ok e && check (bind e r .owned) b
  | .loan r t rw lo hi b =>
    permits e r (access rw) && lo.ok e && hi.ok e && t != r.token &&
      check (rebind e r t (access rw)) b
  | .move r t b => permits e r .owned && t != r.token && check (rebind e r t .owned) b

-- Only the first two errors cross the ABI. Pause observes a finite prefix.
-- Fault means attempting a primitive without its authority or lifetime.
inductive Code | ok | oom | bounds | pause | fault deriving DecidableEq
structure Out where
  code : Code
  state : State
abbrev Oracle := Nat → Bool

def grow (a : Oracle) (s : State) (r : Ref) (n : Nat) : Out :=
  if a s.calls then ⟨.ok, s.tick.put r.slot (some (resize (s.get r.slot) n))⟩
  else ⟨.oom,s⟩

theorem failurePreserves (s : State) (r : Ref) (n : Nat) :
    grow (fun _ => false) s r n = ⟨.oom,s⟩ := rfl

def primitive (a : Oracle) (e : Env) (s : State) (op : Op) : Out :=
  if op.ok e then
    match op with
    | .set d v => ⟨.ok,s.set d (v.eval s)⟩
    | .grow r n => grow a s r (n.eval s).toNat
    | .load d r index =>
      let b := s.get r.slot
      let i := (index.eval s).toNat
      if h : i < b.size then ⟨.ok, s.set d (b.byte ⟨i,h⟩).toUInt64⟩ else ⟨.bounds,s⟩
    | .store r index v =>
      let b := s.get r.slot
      let i := (index.eval s).toNat
      if _h : i < b.size then
        let w : Buffer := ⟨b.size, fun j => if j.val = i then (v.eval s).toUInt8 else b.byte j⟩
        ⟨.ok,s.put r.slot (some w)⟩
      else ⟨.bounds,s⟩
  else ⟨.fault,s⟩

def run (a : Oracle) : Nat → Env → State → Cmd → Out
  | 0, _, s, _ => ⟨.pause,s⟩
  | n+1, e, s, c =>
    match c with
    | .skip => ⟨.ok,s⟩
    | .atom op => primitive a e s op
    | .seq x y =>
      let o := run a n e s x
      if o.code = .ok then run a n e o.state y else o
    | .branch g x y =>
      if g.lhs.ok e && g.rhs.ok e then run a n e s (if g.test s then x else y) else ⟨.fault,s⟩
    | .loop g x =>
      if g.lhs.ok e && g.rhs.ok e then
        if g.test s then
          let o := run a n e s x
          if o.code = .ok then run a n e o.state (.loop g x) else o
        else ⟨.ok,s⟩
      else ⟨.fault,s⟩
    | .localBuf r size x =>
      if (e r.slot).isNone && size.ok e then
        if a s.calls then
          let child := s.tick.put r.slot (some (blank (size.eval s).toNat))
          let o := run a n (bind e r .owned) child x
          ⟨o.code, o.state.put r.slot none⟩
        else ⟨.oom,s⟩
      else ⟨.fault,s⟩
    | .loan r t rw lo hi x =>
      if permits e r (access rw) && lo.ok e && hi.ok e && t != r.token then
        let b := s.get r.slot
        let l := (lo.eval s).toNat
        let h := (hi.eval s).toNat
        if valid : l ≤ h ∧ h ≤ b.size then
          let o := run a n (rebind e r t (access rw)) (s.put r.slot (some (slice b l h valid))) x
          ⟨o.code, o.state.put r.slot (some (putBack b (o.state.get r.slot) l h))⟩
        else ⟨.bounds,s⟩
      else ⟨.fault,s⟩
    | .move r t x =>
      if permits e r .owned && t != r.token then run a n (rebind e r t .owned) s x else ⟨.fault,s⟩

-- One live buffer per slot. No address-valued registers. A loan replaces
-- the unique current token, so an old handle cannot access the same slot.
def Live (e : Env) (s : State) : Prop := ∀ i, (s.heap i).isSome = (e i).isSome
def Good (e : Env) (o : Out) : Prop := o.code ≠ .fault ∧ Live e o.state

theorem present {e : Env} {r : Ref} {k : Kind} (h : permits e r k = true) :
    (e r.slot).isSome = true := by
  unfold permits at h
  cases h' : e r.slot <;> simp_all

theorem Live.set {e : Env} {s : State} (h : Live e s) (d : Nat) (x : Word) :
    Live e (s.set d x) := h
theorem Live.tick {e : Env} {s : State} (h : Live e s) : Live e s.tick := h
theorem Live.replace {e : Env} {s : State} (h : Live e s) (i : Nat)
    (hi : (e i).isSome = true) (b : Buffer) : Live e (s.put i (some b)) := by
  intro j
  by_cases hj : j = i
  · subst j; simp [State.put, hi]
  · simpa [State.put, hj] using h j

theorem Live.fresh {e : Env} {s : State} (h : Live e s) (r : Ref) (b : Buffer) :
    Live (bind e r .owned) (s.put r.slot (some b)) := by
  intro j
  by_cases hj : j = r.slot
  · simp [State.put,bind,hj]
  · simpa [State.put,bind,hj] using h j

theorem Live.close {e : Env} {s : State} {r : Ref} (h : Live (bind e r .owned) s)
    (free : (e r.slot).isNone = true) : Live e (s.put r.slot none) := by
  intro j
  by_cases hj : j = r.slot
  · subst j; simp [State.put, Option.isNone_iff_eq_none.mp free]
  · simpa [State.put,bind,hj] using h j

theorem Live.change {e : Env} {s : State} {r : Ref} {k : Kind}
    (hi : permits e r k = true) (t : Nat) :
    Live (rebind e r t k) s ↔ Live e s := by
  have same : ∀ j, (rebind e r t k j).isSome = (e j).isSome := by
    intro j
    by_cases hj : j = r.slot
    · subst j; simp [rebind, bind, present hi]
    · simp [rebind,bind,hj]
  simp only [Live,same]

def initial (inputs : Nat → Word) : State := ⟨inputs, fun _ => none, 0⟩

def Safe (p : Cmd) : Prop :=
  ∀ (a : Oracle) (fuel : Nat) (inputs : Nat → Word),
    let o := run a fuel empty (initial inputs) p
    o.code ≠ .fault ∧ ∀ i, o.state.heap i = none

end Zag.Safe
