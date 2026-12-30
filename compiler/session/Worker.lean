/- Loaded with the replay function from lib/Replay.lean. Only Zag-generated
   comptime claims enter this worker. Legacy directives run in fresh processes. -/

def checkMessages (msgs : MessageLog) : IO Unit := do
  if msgs.hasErrors then
    throw <| IO.userError ("".intercalate (← msgs.toList.mapM (·.toString)))

structure Request where
  id : String
  proof : String
  goals : List String
  deriving FromJson

def main (args : List String) : IO Unit := do
  unless args == [Lean.versionString] do
    throw <| IO.userError s!"need Lean {args}, got {Lean.versionString}"
  initSearchPath (← findSysroot)
  let opts := ({} : Options).setBool `warningAsError true
  let ctx := Parser.mkInputContext (← IO.FS.readFile "Core.lean") "Proof.lean"
  let (header, parser, msgs) ← Parser.parseHeader ctx
  -- The bundled prelude imports only Init. Initialize its elaborator extensions once.
  unsafe enableInitializersExecution
  let (env, msgs) ← Elab.processHeader header opts msgs ctx (mainModule := `Proof)
  checkMessages msgs
  let st ← Elab.IO.processCommands ctx parser (Elab.Command.mkState env {} opts)
  checkMessages st.commandState.messages
  let core := st.commandState.env
  let base ← importModules #[{module := `Init}] {}
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let id := line.trimAscii.toString
    let request : Request ← IO.ofExcept (Json.parse (← IO.FS.readFile "Request.json") >>= fromJson?)
    unless request.id == id do throw <| IO.userError "stale watch request"
    try
      -- No previous edit is in either input environment. Replay all local
      -- declarations, including the core, into the independent Init kernel.
      let (env, msgs) ← Elab.process request.proof core opts "Proof.lean"
      checkMessages msgs
      let (log, _) ← IO.FS.withIsolatedStreams do
        replay request.goals (← mkModuleData env) base
      IO.println (Json.mkObj [("id", toJson id), ("ok", toJson log)]).compress
    catch e =>
      IO.println (Json.mkObj [("id", toJson id), ("error", toJson (toString e))]).compress
    (← IO.getStdout).flush
