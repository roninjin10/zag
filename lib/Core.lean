import Init

/- Zag 0.1. The captured object is data. Programs need not use the interpreter below. -/
namespace Zag

inductive Ty where
  | ptr (readOnly : Bool)
  | int (bits : Nat)
  | void
  deriving Repr, DecidableEq

inductive Operand where
  | reg (id : Nat)
  | lit (value : Nat)
  deriving Repr, DecidableEq

inductive Op where
  | add | sub | mul | ult | ule | eq | ne | lshr
  deriving Repr, DecidableEq

inductive Inst where
  | alloc (dst : Nat) (ty : Ty)
  | load (dst : Nat) (ty : Ty) (addr : Operand)
  | store (ty : Ty) (value addr : Operand)
  | offset (dst : Nat) (base index : Operand)
  | extend (dst bits : Nat) (a : Operand)
  | binary (dst : Nat) (op : Op) (bits : Nat) (nuw : Bool) (a b : Operand)
  deriving Repr, DecidableEq

inductive Exit where
  | jump (target : Nat)
  | branch (cond : Operand) (yes no : Nat)
  | ret (value : Option Operand)
  deriving Repr, DecidableEq

structure Block where
  label : Nat
  body : List Inst
  exit : Exit
  deriving Repr, DecidableEq

structure Fn where
  params : List Ty
  result : Ty
  blocks : List Block
  deriving Repr, DecidableEq

/-- Object words from the named Mach-O text symbol. -/
structure Text where
  words : List Nat
  deriving Repr, DecidableEq

end Zag

namespace Zag

/-- Scalar post-Sema AIR profile. Arguments are the leading SSA values,
    followed by one unsigned wrapping u32 value per instruction. -/
inductive Arith where
  | add | sub | mul
  deriving Repr, DecidableEq

structure AirInst where
  op : Arith
  lhs : Nat
  rhs : Nat
  deriving Repr, DecidableEq

structure Air where
  arity : Nat
  body : List AirInst
  result : Nat
  deriving Repr, DecidableEq

end Zag

namespace Zag

/-- Events in a dynamic call tree, one path per combination of branch choices.
    The semantics of an event is supplied by the author of a Zag library. -/
structure FlowEvent where
  tag : Nat
  function : Nat
  frame : Nat
  dst : Nat
  src : Nat
  index : Nat
  readonly : Nat
  width : Nat
  serial : Nat

structure Flow where
  functions : List String
  paths : List (List FlowEvent)

end Zag
