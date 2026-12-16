import Lean

/-!
  # Check one theorem against the accepted axiom list

  The project audit and the pinned Sail checks share the same command.
  Importing the command alone lets each check load its own proof modules.
-/

namespace Tests.AxiomAudit

open Lean Elab Command

/-- The axioms a verified result may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `bv_decide` discharges each goal by SAT solving and records the natively
checked LRAT certificate as a per-declaration axiom named
`<decl>._native.bv_decide.ax_*`. Those proofs trust the SAT pipeline (solver +
native LRAT checker), which we accept; this recognizes them so the audit can
allow them while still rejecting `sorryAx` and any other stray axiom. The
match is on the exact last three name components (`._native.bv_decide.ax_*`),
not a substring, so an unrelated declaration whose name merely mentions
`bv_decide` cannot slip through. -/
def isBvDecideCertificate (ax : Name) : Bool :=
  match ax with
  | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
  | _ => false

/-- Fail elaboration if the named constant depends on any axiom outside
`allowedAxioms` (plus `bv_decide` certificates) — in particular on `sorryAx`. -/
elab "#assert_axioms " id:ident : command => do
  let name ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let bad := axioms.filter fun ax =>
    !allowedAxioms.contains ax && !isBvDecideCertificate ax
  unless bad.isEmpty do
    throwError "{name} depends on disallowed axioms: {bad.toList}"

end Tests.AxiomAudit
