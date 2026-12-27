import BtcLean.Impl.ISA.Reflect.Prover
import BtcLean.Impl.ISA.Reflect.Stage
import Lean.Elab.Command

/-!
  # Generator for checked runs

  The generator executes a list of stages with compiled code. It collects the
  named words, and then adds the table, the recorded states and a theorem for
  each stretch to the environment. The kernel checks each theorem by
  computation. A wrong table or state makes the command fail. The table and
  the states are irreducible, because their size makes the elaborator slow.
-/

namespace BtcLean.Impl.ISA.Reflect.Generate

open Lean Elab Command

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
abbrev Mark (σ : Type) := Name × (σ × Nat ⊕ List Reflect.Expr)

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

/-- Follow the stages with compiled code. `place` is the address of the next instruction. -/
def follow {σ : Type} (inputs : Nat) (place : σ → Nat) (advance : Table → σ → Result σ)
    (stages : List (Stage σ)) (start : σ) : Except String (Table × Array (Mark σ)) := do
  let mask := lanes capacity
  let mut defs := Array.replicate inputs Definition.input
  let mut t := table mask defs
  let mut s := start
  let mut marks : Array (Mark σ) := #[]
  for stage in stages do
    match stage with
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
          | .error e => throw s!"{name}: instruction {count - left + i} at {place s}: {e}"
        left := left - now
        part := part + 1
        marks := marks.push
          (if left = 0 then name else name.appendAfter s!"Part{part}", .inl (s, now))
  return (t, marks)

/-- Add the table, the recorded states and the proved stretches to the current namespace.
`setting` makes the fixed data of the run from the table. -/
def emit {σ : Type} [ToExpr σ] (P : Prover) (setting : Lean.Expr → Lean.Expr) (startName : Name)
    (t : Table) (marks : Array (Mark σ)) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let define (n : Name) (type value : Lean.Expr) (doc : String) : CommandElabM Unit :=
    liftCoreM do
      addDecl <| .defnDecl {
        name := space ++ n, levelParams := [], type := type
        value := value, hints := .abbrev, safety := .safe }
      addDocStringCore (space ++ n) doc
      unless n == `setting do setIrreducibleAttribute (space ++ n)
  define `table (mkConst ``Table) (toExpr t) "The words that the run names."
  define `setting (mkConst P.setting) (setting (mkConst (space ++ `table)))
    "The fixed data of the run."
  let G := mkConst (space ++ `setting)
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut last := startName
  let mut from_ := startName
  let mut proof : Option Lean.Expr := none
  for (name, mark) in marks do
    let (s, count) ← match mark with
      | .inl state => pure state
      | .inr es =>
        define name (toTypeExpr (List Reflect.Expr)) (toExpr es) "Words that the run computes."
        continue
    define name (mkConst P.state) (toExpr s) "A state of the run."
    let full := space ++ name
    if count = 0 then
      from_ := full
      proof := none
    else
      let step := name.str "chunk"
      liftCoreM <| addDecl <| .thmDecl {
        name := space ++ step, levelParams := []
        type := mkApp3 (mkConst P.leads) G (mkConst last) (mkConst full)
        value := mkApp5 (mkConst P.checked) G (mkConst last) (mkConst full)
          (mkNatLit count) yes }
      liftCoreM <| addDocStringCore (space ++ step) "The last instructions before this state."
      let one := mkConst (space ++ step)
      let all := match proof with
        | none => one
        | some before => mkAppN (mkConst P.joined)
          #[G, mkConst from_, mkConst last, mkConst full, before, one]
      proof := some all
      liftCoreM <| addDecl <| .thmDecl {
        name := space ++ name.str "leads", levelParams := []
        type := mkApp3 (mkConst P.leads) G (mkConst from_) (mkConst full)
        value := all }
      liftCoreM <| addDocStringCore (space ++ name.str "leads") "The run reaches this state."
    last := full

end BtcLean.Impl.ISA.Reflect.Generate
