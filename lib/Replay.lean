import Lean.Replay
import Lean.Environment

open Lean

/- No proof modules are imported. Replay their logical declarations in a clean
   kernel environment, then examine the actual theorem types, not diagnostic text. -/
partial def audit (env : Kernel.Environment) (todo : List Name)
    (seen : NameSet := {}) : IO Unit := do
  match todo with
  | [] => return
  | n :: ns =>
    if seen.contains n then return ← audit env ns seen
    let some c := env.find? n | throw <| IO.userError s!"missing dependency {n}"
    if let .axiomInfo _ := c then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"forbidden axiom {n}"
    audit env (c.getUsedConstantsAsSet.toList ++ ns) (seen.insert n)

def main (goals : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (m, _) ← readModuleData "Proof.olean"
  let base ← importModules #[{module := `Init}] {}
  let mut ds : Std.HashMap Name ConstantInfo := {}
  for c in m.constants do
    if c.isAxiom then throw <| IO.userError s!"new axiom {c.name}"
    if ds.contains c.name || (base.find? c.name).isSome then
      throw <| IO.userError s!"duplicate declaration {c.name}"
    ds := ds.insert c.name c
  let env ← base.toKernelEnv.replay ds
  let mut roots := []
  for goal in goals, i in [:goals.length] do
    let name := s!"Zag.checked{i}".toName
    let some (.thmInfo thm) := env.find? name |
      throw <| IO.userError s!"missing proof {name}"
    let expected := mkAppN (mkConst (goal.splitOn " " |>.head!).toName)
      (((goal.splitOn " ").drop 1).map fun n => mkConst n.toName).toArray
    unless thm.type == expected do
      throw <| IO.userError s!"statement mismatch at {name}, expected {goal}"
    roots := name :: roots
  if roots.isEmpty then throw <| IO.userError "empty proof request"
  audit env roots
  IO.println s!"kernel replay accepted {roots.length}"
