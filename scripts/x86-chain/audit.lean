import ModuleAudit
open Lean Meta
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (args.map fun a => ({ module := a.toName } : Import)).toArray {} (trustLevel := 1024) (loadExts := true)
  let (c, _) ← (ModuleAudit.run ModuleAudit.btcLeanPolicy env).toIO { fileName := "<a>", fileMap := default } { env }
  return c
