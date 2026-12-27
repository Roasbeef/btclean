import Lean
import ModuleAudit
/-!
  # The module-discipline audit executable

  `lake exe module-audit` imports the built library at runtime (the same
  posture as batteries' `runLinter`) and applies the policy in
  `ModuleAudit.lean`. Violations print with their module and the executable
  exits nonzero, failing CI alongside `lake build`/`lake test`/`lake lint`.

  It audits every library in `ModuleAudit.productionPolicies` (`BtcLean`
  and `LeanScript`). The `needs` entry of the executable in `lakefile.lean`
  makes the built libraries a prerequisite, so `lake exe module-audit`
  rebuilds stale `.olean`s before it loads them. The checker in
  `ModuleAudit` is independent of the audited library.

  The library is too large to load at once on a machine with 16 GB. The
  audit therefore splits the modules into batches, and it checks each batch in
  its own process. A process imports the modules of its batch and everything
  they import. Each rule only reads a declaration, its module and what that
  module imports, so a batch gives the same verdict as the whole library.
  `lake build` of the root modules still rejects two declarations of one name.

  The executable links none of the audited code.
-/

open Lean Meta

/-- The compiled files of one batch stay below this number of bytes, unless one
module with its imports is larger. -/
def batchBytes : Nat := 5_000_000_000

/-- Whether a module belongs to an audited library. -/
def audited (m : Name) : Bool :=
  ModuleAudit.productionPolicies.any fun p => p.libraryPrefix.isPrefixOf m

/-- The audited modules, each with its audited imports and the size of its
`.olean` file. An imported module comes before the modules that import it. -/
partial def visit (sources : SearchPath) (m : Name) :
    StateT (Array Name × Std.HashMap Name (Array Name × Nat) × NameSet) IO Unit := do
  if (← get).2.2.contains m then return
  modify fun (order, facts, seen) => (order, facts, seen.insert m)
  let some file ← sources.findModuleWithExt "lean" m
    | throw <| IO.userError s!"module audit: no source file for {m}"
  let header ← parseImports' (← IO.FS.readFile file) file.toString
  let imports := header.imports.map (·.module) |>.filter audited
  for i in imports do
    visit sources i
  let size := (← (← findOLean m).metadata).byteSize.toNat
  modify fun (order, facts, seen) => (order.push m, facts.insert m (imports, size), seen)

/-- Add `m` and its imports to a batch of the given size. -/
partial def extend (facts : Std.HashMap Name (Array Name × Nat)) (m : Name) :
    StateM (NameSet × Nat) Unit := do
  if (← get).1.contains m then return
  let (imports, size) := facts.getD m (#[], 0)
  modify fun (batch, total) => (batch.insert m, total + size)
  for i in imports do
    extend facts i

/-- Split the modules into batches. A batch is the list of modules to import.
The second result is every module that a batch loads. -/
def split (order : Array Name) (facts : Std.HashMap Name (Array Name × Nat)) :
    Array (Array Name) × NameSet := Id.run do
  let mut batches := #[]
  let mut tops := #[]
  let mut batch : NameSet := {}
  let mut total := 0
  let mut covered : NameSet := {}
  for m in order do
    if batch.contains m || covered.contains m then continue
    let (_, grown, size) := (extend facts m).run (batch, total)
    if size > batchBytes && !tops.isEmpty then
      batches := batches.push tops
      covered := batch.foldl (init := covered) NameSet.insert
      let (_, fresh, size) := (extend facts m).run ({}, 0)
      tops := #[m]
      batch := fresh
      total := size
    else
      tops := tops.push m
      batch := grown
      total := size
  if !tops.isEmpty then
    batches := batches.push tops
    covered := batch.foldl (init := covered) NameSet.insert
  return (batches, covered)

/-- Import the modules of one batch and audit them. -/
unsafe def auditBatch (modules : Array Name) : IO UInt32 := do
  enableInitializersExecution
  let env ← importModules (modules.map fun m => { module := m }) {}
    (trustLevel := 1024) (loadExts := true)
  let mut code : UInt32 := 0
  for policy in ModuleAudit.productionPolicies do
    let (c, _) ← (ModuleAudit.run policy env).toIO
      { fileName := "<module-audit>", fileMap := default } { env }
    if c != 0 then code := c
  return code

/-- Audit the built libraries, one batch per process. With `--batch`, audit the
modules that standard input names. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if args == ["--batch"] then
    let names := (← (← IO.getStdin).readToEnd).splitOn "\n" |>.filter (!·.isEmpty)
    return ← auditBatch (names.map String.toName).toArray
  let sources ← getSrcSearchPath
  let roots := ModuleAudit.productionPolicies.map (·.libraryPrefix)
  let (_, order, facts, _) ← (roots.forM (visit sources)).run (#[], {}, {})
  -- A root module is only a list of imports, so no batch imports it.
  for root in roots do
    let (data, _) ← readModuleData (← findOLean root)
    unless data.constNames.isEmpty do
      throw <| IO.userError s!"module audit: the root module {root} has declarations"
  let modules := order.filter fun m => !roots.contains m
  let (batches, covered) := split modules facts
  if let some m := modules.find? (!covered.contains ·) then
    throw <| IO.userError s!"module audit: no batch loads {m}"
  let mut code : UInt32 := 0
  for h : i in [0:batches.size] do
    IO.println s!"module audit: batch {i + 1} of {batches.size}"
    (← IO.getStdout).flush
    let child ← IO.Process.spawn
      { cmd := (← IO.appPath).toString, args := #["--batch"], stdin := .piped }
    let (input, child) ← child.takeStdin
    input.putStr ("\n".intercalate (batches[i].toList.map (·.toString (escape := false))))
    input.flush
    let c ← child.wait
    if c != 0 then
      IO.eprintln s!"module audit: batch {i + 1} failed with exit code {c}"
      code := 1
  if code == 0 then
    IO.println s!"module audit: {modules.size} modules in {batches.size} batches, no violations"
  return code
