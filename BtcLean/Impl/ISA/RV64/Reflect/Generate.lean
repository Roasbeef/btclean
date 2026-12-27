import BtcLean.Impl.ISA.RV64.Reflect.Phase
import BtcLean.Impl.ISA.RV64.Reflect.WideStretch
import Lean.Elab.Command

/-!
  # Generator for checked runs

  The command `reflect_run` executes a list of phases with compiled code. It
  collects the named words, and then adds the table, the recorded states and a
  theorem for each stretch to the environment. The kernel checks each theorem
  by computation. A wrong table or state makes the command fail. The table and the
  states are irreducible, because their size makes the elaborator slow.

  The command `reflect_wide` does the same on the machine with the added
  instructions, where the run computes with known numbers and calls no function.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open Lean Elab Command
open BtcLean.Impl.ISA.Reflect hiding Expr

/-- A balanced search tree. -/
private partial def searchTree (a : Array (Nat × Nat)) (lo hi : Nat) : SearchTree :=
  if lo ≥ hi then .nil else
    let mid := (lo + hi) / 2
    .node a[mid]!.1 a[mid]!.2 (searchTree a lo mid) (searchTree a (mid + 1) hi)

/-- The definitions by name. -/
private partial def indexTree (a : Array Definition) (i stride : Nat) : IndexTree :=
  if i ≥ a.size then .nil else
    .node a[i]! (indexTree a (i + stride) (2 * stride)) (indexTree a (i + 2 * stride) (2 * stride))

/-- The table of some definitions. The first ones are free words. The search tree also has
the sums that consist of one name. -/
private def table (mask : Nat) (defs : Array Definition) : Table :=
  let names := (defs.mapIdx fun i d => (d.key, i)).filter fun p => p.1 != 0
  let units := defs.mapIdx fun i _ => ((Definition.sum (1 <<< (64 * i))).key, i)
  let keys := names ++ units
  let keys := keys.qsort fun x y => x.1 < y.1
  ⟨searchTree keys 0 keys.size, indexTree defs 0 1, mask⟩

/-- The largest number of instructions that the kernel checks at once. -/
private def chunk : Nat := 200

/-- A result with its name. A state has the number of instructions of its stretch. The
number is zero if the state only has a definition. -/
private abbrev Mark := Name × (Snapshot × Nat ⊕ List BtcLean.Impl.ISA.Reflect.Expr)

/-- Repeat a computation and add each missing definition to the table. -/
private partial def complete {α : Type} (mask : Nat) (compute : Table → Result α) (t : Table)
    (defs : Array Definition) : Except String (α × Table × Array Definition) :=
  match compute t with
  | .ok a => .ok (a, t, defs)
  | .fail n => .error s!"reason {n}"
  | .miss d =>
    let defs := defs.push d
    if defs.size > capacity then .error s!"more than {capacity} words"
    else complete mask compute (table mask defs) defs

/-- Follow the phases with compiled code. -/
private def follow (inputs : Nat) (advance : Table → Snapshot → Result Snapshot)
    (phases : List Phase) (start : Snapshot) : Except String (Table × Array Mark) := do
  let mask := lanes capacity
  let mut defs := Array.replicate inputs Definition.input
  let mut t := table mask defs
  let mut s := start
  let mut marks : Array Mark := #[]
  for phase in phases do
    match phase with
    | .goto name next =>
      s := next s
      marks := marks.push (name, .inl (s, 0))
    | .also name compute =>
      let (es, t', defs') ← complete mask compute t defs
      t := t'
      defs := defs'
      marks := marks.push (name, .inr es)
    | .run name count =>
      let mut left := count
      let mut part := 0
      while left > 0 do
        let now := min left chunk
        for i in [0:now] do
          match complete mask (advance · s) t defs with
          | .ok (s', t', defs') =>
            s := s'
            t := t'
            defs := defs'
          | .error e => throw s!"{name}: instruction {count - left + i} at {s.pc}: {e}"
        left := left - now
        part := part + 1
        marks := marks.push
          (if left = 0 then name else .mkSimple s!"{name}{part}", .inl (s, now))
  return (t, marks)

/-- Add the table, the recorded states and the proved stretches to the current namespace. -/
private def generate (wide : Bool) (code shapes : Ident) (entry : Option Ident) (inputs : Nat)
    (start phases : Ident) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let resolve (i : Ident) := liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
  let codeName ← resolve code
  let shapesName ← resolve shapes
  let startName ← resolve start
  let phasesName ← resolve phases
  let env ← getEnv
  let opts ← getOptions
  let eval (α : Type) (n : Name) : CommandElabM α := unsafe do
    ofExcept (env.evalConst α opts n)
  let codeV ← eval CodeNumeral codeName
  let shapesV ← eval (List Shape) shapesName
  let (entryName, entryV) ← match entry with
    | some entry => do
      let name ← resolve entry
      pure (mkConst name, ← eval Nat name)
    | none => pure (mkNatLit 0, 0)
  let once := fun t s =>
    if wide then wideAdvance t shapesV codeV s else advance t shapesV codeV entryV s
  let startV ← eval Snapshot startName
  let phasesV ← eval (List Phase) phasesName
  let (t, marks) ← match follow inputs once phasesV startV with
    | .ok r => pure r
    | .error e => throwError e
  let define (n : Name) (doc : String) (type value : Expr) : CommandElabM Unit := liftCoreM do
    addDecl <| .defnDecl {
      name := space ++ n, levelParams := [], type := type
      value := value, hints := .abbrev, safety := .safe }
    addDocStringCore (space ++ n) doc
    unless n == `setting do setIrreducibleAttribute (space ++ n)
  define `table "The table of the named words." (mkConst ``Table) (toExpr t)
  define `setting "The code, the memory regions and the table of the run." (mkConst ``Setting)
    (mkApp4 (mkConst ``Setting.mk) (mkConst (space ++ `table)) (mkConst shapesName)
      (mkConst codeName) entryName)
  let setting := mkConst (space ++ `setting)
  let (leads, checked, joined) := if wide then
      (``Setting.WideLeads, ``Setting.wideLeads_of_check, ``Setting.WideLeads.trans)
    else (``Setting.Leads, ``Setting.leads_of_check, ``Setting.Leads.trans)
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut last := startName
  let mut from_ := startName
  let mut proof : Option Expr := none
  for (name, mark) in marks do
    let (s, count) ← match mark with
      | .inl state => pure state
      | .inr es =>
        define name "The computed words."
          (toTypeExpr (List BtcLean.Impl.ISA.Reflect.Expr)) (toExpr es)
        continue
    define name "A recorded state of the run." (mkConst ``Snapshot) (toExpr s)
    let full := space ++ name
    if count = 0 then
      from_ := full
      proof := none
    else
      let step := name.str "chunk"
      liftCoreM <| addDecl <| .thmDecl {
        name := space ++ step, levelParams := []
        type := mkApp3 (mkConst leads) setting (mkConst last) (mkConst full)
        value := mkApp5 (mkConst checked) setting (mkConst last) (mkConst full)
          (mkNatLit count) yes }
      let one := mkConst (space ++ step)
      let all := match proof with
        | none => one
        | some before => mkAppN (mkConst joined)
          #[setting, mkConst from_, mkConst last, mkConst full, before, one]
      proof := some all
      liftCoreM <| addDecl <| .thmDecl {
        name := space ++ name.str "leads", levelParams := []
        type := mkApp3 (mkConst leads) setting (mkConst from_) (mkConst full)
        value := all }
    last := full

/-- `reflect_run code shapes entry inputs start phases` adds `table`, `setting`, the recorded
states and the proved stretches to the current namespace. `inputs` is the number of free
words, including name 0. -/
elab "reflect_run " code:ident shapes:ident entry:ident inputs:num start:ident phases:ident :
    command => generate false code shapes entry inputs.getNat start phases

/-- `reflect_wide code shapes inputs start phases` does the same for a run on the machine with
the added instructions. The run calls no function. -/
elab "reflect_wide " code:ident shapes:ident inputs:num start:ident phases:ident : command =>
  generate true code shapes none inputs.getNat start phases

end BtcLean.Impl.ISA.RV64.Reflect
