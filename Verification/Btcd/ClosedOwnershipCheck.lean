import Perennial.Golang.Theory
import Lean

/-!
  # A build check against closed entailments of owned state

  A closed entailment `⊢ P` (`EmpValid P`, or `emp ⊢ P`, or `True ⊢ P`) holds
  at every resource, the unit resource included. If `P` asserts ownership of
  heap or ghost state, no resource below the unit carries it, so `⊢ P` is false
  and every declaration that takes it as a hypothesis is true for no reason
  (finding 42 in `findings.md`; `Txscript/Init/ClosedOwnership.lean` proves
  `iOwn_closed_false`). This module turns that rule into a check that runs at
  elaboration time: `closedOwnershipViolations` walks the declarations of a set
  of modules and returns each one that takes such a hypothesis, and
  `ClosedOwnershipAudit.lean` and `ClosedOwnershipAuditFinality.lean` run it
  over the `GoProof` library with `run_cmd`, so `lake build GoProof` fails on a
  violation. The negative fixture at the end of this module shows that the
  check flags the shapes it claims to flag and passes the ones it claims to
  pass; the fixture fails the build of this module if it stops doing so.

  ## Which declarations are inspected

  Every constant compiled in a selected module except recursors, inductive
  types and quotient constants: theorems, definitions, axioms, opaque
  constants and constructors, private ones included, but not the generated
  internal ones (names with a component starting with `_`, such as a
  structure's `_flat_ctor`). A private name is
  `_private.<module>.0.<name>`, so the internal test is made on `<name>`,
  not on the private prefix. A structure's fields are the explicit binders of
  its constructor, so a structure or class field is checked as a constructor
  binder (and also as a binder of the generated `mk.injEq` and `mk.inj`
  theorems).

  ## Which hypothesis shapes are detected

  A hypothesis is a binder of the declaration's type, peeled through `∀` and
  `→` at every depth. For a definition whose type ends in `Prop`, the binders
  of its body (under its parameters) are hypotheses too, so a contract defined
  as `def C : Prop := (⊢ P) → …` is caught. A binder type is a closed
  entailment when, after stripping its own leading `∀` binders, it is
  `EmpValid P`, `Entails emp P` or `Entails (pure True) P`, or it is an
  application of a definition whose body, unfolded with its arguments (at
  most eight times), is one of these.

  ## When `P` counts as owning state

  `P` owns state when it contains an ownership atom outside the
  positions below: `iOwn`, `UPred.ownM`, the typed points-to `typedPointsto`
  (`l ↦ v`, `l ↦□ v`, `l ↦{dq} v`), `heapPointsto` and `naHeapPointsto`. Any
  other constant reached is unfolded through its definition, transitively, so
  a named proposition such as `SpendPathGlobals GF S` or a package fact whose
  instance contains a points-to is found. The positions not searched are the
  operands of a wand `-∗` or a BI implication `→`, the argument of a pure
  proposition `⌜φ⌝`, a weakest precondition `Wp.wp`, and any application of a
  theorem (a proof term). A closed Hoare triple, a closed wand, and a closed
  pure fact therefore pass: each is satisfiable when its premises are. Every
  connective other than the wand and implication is searched in all its
  operands, including both sides of a disjunction.

  ## What it cannot detect (false negatives)

  * A closed entailment that is not a binder: one inside a conjunction
    (`(⊢ P) ∧ Q`), an existential or a `Prop` structure that is not itself
    declared in a selected module, or a typeclass field of a class declared in
    a dependency.
  * A binder whose type is a closed entailment only after unfolding a
    definition more than eight times, or after reduction that is not a plain
    delta-and-beta step (a `match`, a projection of a structure value, an
    instance argument that is a variable).
  * Ownership in the conclusion of a wand or implication: `⊢ emp -∗ l ↦ v`
    is as false as `⊢ l ↦ v` but passes, because the check does not decide
    whether a wand's premise supplies what its conclusion owns.
  * Ownership hidden behind a local variable: a proposition variable `P`, a
    function variable applied to arguments, or a typeclass instance passed as
    a variable.
  * Ownership reached only through an opaque constant, an axiom, or a
    constant whose body is not available.
  * An entailment `Q ⊢ P` whose premise `Q` is not literally `emp` or `True`
    but is equivalent to one of them.
  * The allowlist is per declaration name, not per hypothesis: an
    allowlisted declaration that gains a second closed-ownership hypothesis
    stays allowlisted.

  * A module that is not imported by the audit module escapes the check.
    `requireImported` fails the audit when a source file under the audited
    directories is not imported, but Lake does not record the directory
    listing as an input, so this runs only when the audit module is rebuilt
    (on a fresh build, or when anything it imports changes).

  The check over-approximates in three ways, and a satisfiable case it flags
  is resolved by an allowlist entry with a reason. It searches every operand
  of a disjunction and every argument of an application, so `⊢ ⌜φ⌝ ∨ l ↦ v`
  is flagged. It searches the operand of an update modality and the
  proposition of an invariant, so a true `⊢ |==> ∃ γ, iOwn γ a` (ghost
  state that the update allocates) is flagged. And a typed points-to
  `l ↦ v` is always an atom, so its instance is not inspected: the read-only
  points-to of a variable of a field-less struct type (`binary.LittleEndian`,
  wire's `littleEndian`) is the pure fact that its address is not null
  (`littleEndian_global`), and is flagged and allowlisted by declaration
  name.

  `lake build GoProof` builds the audits; the repository's CI does not build
  `GoProof` (Perennial has no build cache), so the check runs where the Go
  proofs are built, not in CI.
-/

open Lean

namespace ClosedOwnership

/-- The constants whose presence in a proposition means it asserts ownership of heap or ghost
state. -/
def ownershipAtoms : List Name :=
  [``Iris.iOwn, ``UPred.ownM, ``Perennial.typedPointsto, ``Perennial.heapPointsto,
    ``Perennial.naHeapPointsto]

/-- The constants whose operands are not searched: a wand, a BI implication, a pure
proposition, and a weakest precondition. -/
def opaqueHeads : List Name :=
  [``Iris.BI.BIBase.wand, ``Iris.BI.BIBase.imp, ``Iris.BI.BIBase.pure, ``Iris.Wp.wp]

/-- The memo table of `ownsExpr`: for each constant visited, whether its body owns state. -/
abbrev OwnsM := StateT (NameMap Bool) CoreM

mutual

/-- Whether the expression `e` contains an ownership atom outside the operands of the constants
in `opaqueHeads` and outside proof terms, unfolding definitions transitively. -/
partial def ownsExpr (e : Expr) : OwnsM Bool := do
  match e with
  | .mdata _ b => ownsExpr b
  | .lam _ _ b _ => ownsExpr b
  | .letE _ _ v b _ => return (← ownsExpr v) || (← ownsExpr b)
  | .proj _ _ b => ownsExpr b
  | .const c _ => ownsConst c
  | .app .. =>
    let fn := e.getAppFn
    if let .const c _ := fn then
      if opaqueHeads.contains c then return false
      if ownershipAtoms.contains c then return true
      if (← getEnv).find? c matches some (.thmInfo _) then return false
      if ← ownsConst c then return true
    else if ← ownsExpr fn then return true
    e.getAppArgs.anyM ownsExpr
  | _ => return false

/-- Whether the constant `c` is an ownership atom or a definition whose body owns state; theorems
and constants without a body do not. -/
partial def ownsConst (c : Name) : OwnsM Bool := do
  if ownershipAtoms.contains c then return true
  if opaqueHeads.contains c then return false
  if let some r := (← get).find? c then return r
  modify (·.insert c false)
  let r ← match (← getEnv).find? c with
    | some (.defnInfo v) => ownsExpr v.value
    | _ => pure false
  modify (·.insert c r)
  return r

end

/-- The proposition `P` when `t`, after stripping its leading binders, is a closed entailment
`⊢ P`, `emp ⊢ P` or `True ⊢ P`, unfolding a definition at its head at most `fuel` times. -/
partial def closedEntailment? (env : Environment) (t : Expr) (fuel : Nat := 8) : Option Expr :=
  let t := t.consumeMData
  match t with
  | .forallE _ _ b _ => closedEntailment? env b fuel
  | _ =>
    if t.isAppOfArity ``Iris.BI.BIBase.EmpValid 3 then some t.appArg!
    else if t.isAppOfArity ``Iris.BI.BIBase.Entails 4 && isClosedPremise (t.getArg! 2) then
      some t.appArg!
    else
      match fuel, t.getAppFn with
      | fuel + 1, .const c us =>
        match env.find? c with
        | some (.defnInfo v) =>
          closedEntailment? env ((v.value.instantiateLevelParams v.levelParams us).beta
            t.getAppArgs) fuel
        | _ => none
      | _, _ => none
where
  /-- Whether a premise is literally `emp` or `⌜True⌝`. -/
  isClosedPremise (p : Expr) : Bool :=
    let p := p.consumeMData
    p.isAppOfArity ``Iris.BI.BIBase.emp 2 ||
      (p.isAppOfArity ``Iris.BI.BIBase.pure 3 && p.appArg!.consumeMData.isConstOf ``True)

/-- The types of the hypotheses of a type or a `Prop` body: the binder types met while peeling
`∀`, `→` and `λ` binders. -/
partial def binderTypes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e.consumeMData with
  | .forallE _ d b _ => binderTypes b (acc.push d)
  | .lam _ d b _ => binderTypes b (acc.push d)
  | _ => acc

/-- Whether a type ends in `Prop` after its binders. -/
partial def returnsProp (t : Expr) : Bool :=
  match t.consumeMData with
  | .forallE _ _ b _ => returnsProp b
  | .sort .zero => true
  | _ => false

/-- The hypotheses of the declaration `info` to inspect: the binders of its type, and for a
definition whose type ends in `Prop`, the binders of its body. -/
def declHypotheses (info : ConstantInfo) : Array Expr :=
  let fromType := binderTypes info.type
  match info with
  | .defnInfo v => if returnsProp v.type then binderTypes v.value fromType else fromType
  | _ => fromType

/-- Whether the declaration `info` is of a kind the check inspects. -/
def inspected : ConstantInfo → Bool
  | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ | .ctorInfo _ => true
  | _ => false

/-- The module a declaration was compiled in, when it is imported. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- Whether the declaration `info` takes a hypothesis that is a closed entailment of owned
state. -/
def violates (info : ConstantInfo) : OwnsM Bool := do
  let env ← getEnv
  for t in declHypotheses info do
    if let some p := closedEntailment? env t then
      if ← ownsExpr p then return true
  return false

/-- The declarations the check inspects in the modules selected by `inScope`. Declarations
compiled in the current file are included when `inScope` accepts the current module's name. -/
def candidates (inScope : Name → Bool) : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  return env.constants.fold (init := #[]) fun acc n info =>
    if !inspected info then acc else
    if (privateToUserName n).isInternalDetail then acc else
    match moduleOf env n with
    | some m => if inScope m then acc.push info else acc
    | none => if inScope env.mainModule then acc.push info else acc

/-- The declarations among `infos` that take a hypothesis that is a closed entailment of owned
state, sorted by name. -/
def violationsAmong (infos : Array ConstantInfo) : CoreM (Array Name) := do
  let (found, _) ← (infos.filterM violates).run {}
  return (found.map (·.name)).qsort Name.lt

/-- The declarations of the modules selected by `inScope` that take a hypothesis that is a closed
entailment of owned state, sorted by name. Declarations compiled in the current file are
included when `inScope` accepts the current module's name. -/
def closedOwnershipViolations (inScope : Name → Bool) : CoreM (Array Name) := do
  violationsAmong (← candidates inScope)

/-- Run the check over the modules selected by `inScope` and fail with one line per flagged
declaration that is not allowlisted. An allowlist entry is a declaration name with the reason its
hypothesis is satisfiable, and it covers that name only (an allowlisted constructor would need its
generated `inj` and `injEq` theorems listed too). The check also fails if an allowlist entry is
not flagged, so a stale entry is removed, and if `inScope` selects no declaration at all, so that
an audit whose module filter matches nothing does not pass as "0 flagged". -/
def runAudit (inScope : Name → Bool) (allowlist : List (Name × String)) : CoreM Unit := do
  let infos ← candidates inScope
  if infos.isEmpty then
    throwError "closed-ownership check failed: the module filter selects no declaration"
  let found ← violationsAmong infos
  let names := allowlist.map (·.1)
  let bad := found.filter (!names.contains ·)
  let stale := names.filter (!found.contains ·)
  unless bad.isEmpty && stale.isEmpty do
    throwError m!"closed-ownership check failed.\n\
      Declarations with a closed entailment of owned state as a hypothesis \
      (finding 42; a fact about package state is a precondition): {bad}\n\
      Allowlist entries that are no longer flagged: {stale}"
  logInfo m!"closed-ownership check: {infos.size} inspected, {found.size} flagged, \
    all allowlisted"

/-- The module name of the source file `path`, relative to `root`. -/
def moduleOfPath (root path : System.FilePath) : Name :=
  let rel := (path.toString.drop (root.toString.length + 1)).toString
  let comps := (rel.dropEnd ".lean".length).toString.splitOn "/"
  comps.foldl Name.str .anonymous

/-- Fail unless every module whose source is under `root/dir` for a directory in `dirs`, or is
`root/file.lean` for a name in `files`, is imported into the current environment. The audits
use it so that a new proof module cannot escape the check by not being imported. The path is
relative to the working directory, which is the package root when Lake builds the module. -/
def requireImported (root : System.FilePath) (dirs files : List String) : CoreM Unit := do
  unless ← root.isDir do
    throwError m!"closed-ownership check: {root} is not a directory; build with Lake from the \
      package root"
  let mut paths : Array System.FilePath := files.toArray.map fun f => root / (f ++ ".lean")
  for d in dirs do
    paths := paths ++ (← (root / d).walkDir).filter (·.extension == some "lean")
  let imported := (← getEnv).header.moduleNames
  let missing := (paths.map (moduleOfPath root)).filter (!imported.contains ·)
  unless missing.isEmpty do
    throwError m!"closed-ownership check: modules not imported by the audit: {missing}"

end ClosedOwnership

/-! ## Negative fixture

The declarations below are in the namespace `ClosedOwnershipFixture`, which the production audits
do not inspect (this module is outside their scope). The `run_cmd` at the end requires that the
check flags exactly the `bad` declarations and none of the `ok` ones. -/

namespace ClosedOwnershipFixture
open Iris Iris.BI Perennial

set_option linter.unusedSectionVars false

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]

/-- A closed points-to as a hypothesis: flagged. -/
theorem bad_pointsto (l : Loc) (v : w64) (_h : ⊢ (l ↦ v : IProp GF)) : True := trivial

/-- A closed persistent points-to inside a separating conjunction under an existential: flagged. -/
theorem bad_exists (l : Loc) (_h : ⊢ ∃ v : w64, (l ↦□ v : IProp GF) ∗ ⌜v = v⌝) : True := trivial

/-- A closed points-to behind a universally quantified hypothesis: flagged. -/
theorem bad_forall (l : Loc) (_h : ∀ v : w64, ⊢ (l ↦□ v : IProp GF)) : True := trivial

/-- A named proposition whose body is a points-to. -/
noncomputable def namedPointsto (l : Loc) : IProp GF := iprop(∃ v : w64, l ↦□ v)

/-- A closed entailment of a named proposition whose body is a points-to: flagged. -/
theorem bad_named (l : Loc) (_h : ⊢ namedPointsto (GF := GF) l) : True := trivial

/-- A closed entailment written as `emp ⊢ P`: flagged. -/
theorem bad_entails_emp (l : Loc) (_h : emp ⊢ namedPointsto (GF := GF) l) : True := trivial

/-- A hypothesis that is a closed points-to behind a `Prop`-valued definition. -/
def HiddenClosed (l : Loc) : Prop := ⊢ namedPointsto (GF := GF) l

/-- A hypothesis whose type unfolds to a closed points-to: flagged. -/
theorem bad_hidden (l : Loc) (_h : HiddenClosed (GF := GF) l) : True := trivial

/-- A contract defined as a proposition with a closed points-to premise: flagged. -/
def BadContract (l : Loc) : Prop := (⊢ namedPointsto (GF := GF) l) → True

/-- A structure with a closed points-to field. -/
structure BadFields (l : Loc) : Prop where
  /-- The field that is a closed points-to: its constructor is flagged. -/
  closed : ⊢ namedPointsto (GF := GF) l

/-- A closed wand whose premise owns the points-to: not flagged. -/
theorem ok_wand (l : Loc) (_h : ⊢ namedPointsto (GF := GF) l -∗ namedPointsto l) : True :=
  trivial

/-- A closed pure fact: not flagged. -/
theorem ok_pure (_h : ⊢ (⌜(1 : Nat) = 1⌝ : IProp GF)) : True := trivial

/-- An entailment with an owned premise: not flagged. -/
theorem ok_premise (l : Loc) (_h : namedPointsto (GF := GF) l ⊢ ∃ v : w64, l ↦□ v) : True :=
  trivial

/-- An owned precondition of a persistent closed wand (the shape of a Hoare triple): not
flagged. -/
theorem ok_triple (l : Loc) (P : IProp GF)
    (_h : ⊢ □ ∀ Φ : IProp GF, namedPointsto l -∗ (P -∗ Φ) -∗ Φ) : True := trivial

/-- A closed entailment written as `True ⊢ P`: flagged. -/
theorem bad_entails_true (l : Loc) (_h : (⌜True⌝ : IProp GF) ⊢ namedPointsto l) : True :=
  trivial

/-- A private theorem with a closed points-to hypothesis: flagged. -/
private theorem bad_private (l : Loc) (_h : ⊢ namedPointsto (GF := GF) l) : True := trivial

/-- A private structure with a closed points-to field. -/
private structure BadPrivateFields (l : Loc) : Prop where
  /-- The field that is a closed points-to: the private constructor is flagged. -/
  closed : ⊢ namedPointsto (GF := GF) l

/-- A public theorem whose hypothesis is the private structure: not flagged itself, because the
structure is an inductive type and is not unfolded; its constructor is flagged instead. -/
theorem ok_private_user (l : Loc) (_h : BadPrivateFields (GF := GF) l) : True := trivial

/-- A closed weakest precondition whose postcondition owns a points-to: not flagged, because the
operands of a weakest precondition are not searched. -/
theorem ok_wp (e : Perennial.Expr) (l : Loc)
    (_h : ⊢ (WP e {{ fun _ => namedPointsto l }} : IProp GF)) : True := trivial

end

section
variable {GF : BundledGFunctors} {F} [RFunctorContractive F] [ElemG GF F]

/-- A closed ghost ownership as a hypothesis: flagged. -/
theorem bad_iOwn (γ : GName) (v : F.ap (IProp GF)) (_h : ⊢ iOwn (GF := GF) γ v) : True :=
  trivial

end

end ClosedOwnershipFixture

open Lean Elab Command in
run_cmd liftTermElabM do
  let found ← ClosedOwnership.closedOwnershipViolations
    fun m => m == `ClosedOwnershipCheck
  let fixture := found.filter fun n => (`ClosedOwnershipFixture).isPrefixOf (privateToUserName n)
  let expected : Array Name := #[``ClosedOwnershipFixture.BadContract,
    ``ClosedOwnershipFixture.BadFields.mk, ``ClosedOwnershipFixture.bad_entails_emp,
    ``ClosedOwnershipFixture.bad_entails_true, ``ClosedOwnershipFixture.bad_exists,
    ``ClosedOwnershipFixture.bad_forall, ``ClosedOwnershipFixture.bad_hidden,
    ``ClosedOwnershipFixture.bad_iOwn, ``ClosedOwnershipFixture.bad_named,
    ``ClosedOwnershipFixture.bad_pointsto, ``ClosedOwnershipFixture.bad_private,
    ``ClosedOwnershipFixture.BadPrivateFields.mk]
  unless isPrivateName ``ClosedOwnershipFixture.bad_private &&
      isPrivateName ``ClosedOwnershipFixture.BadPrivateFields.mk do
    throwError "closed-ownership fixture: the private fixture names did not resolve as private"
  unless fixture == expected.qsort Name.lt do
    throwError m!"closed-ownership fixture: expected {expected.qsort Name.lt}, flagged {fixture}"

open Lean Elab Command in
run_cmd liftCoreM do
  let failed ← try ClosedOwnership.runAudit (fun _ => false) []; pure false catch _ => pure true
  unless failed do
    throwError "closed-ownership fixture: an audit that inspects no declaration passed"
