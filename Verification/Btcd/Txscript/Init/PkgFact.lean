import Perennial.Golang.Theory

/-!
  # Package state as a persistent precondition

  A Go package variable holds its initialiser's value only after the package
  initialiser has run, so a fact about it is an ownership fact (a read-only
  points-to, an `iOwn` of the heap) and has to be carried by the proof that
  ran the initialiser. It cannot be a closed entailment `⊢ P`: a closed
  entailment holds at the unit resource, where no `iOwn` holds
  (`Txscript/Init/ClosedOwnership.lean`). Every fact about package state is
  therefore a precondition of the triples that read it.

  `pkgFact name deps P` registers the persistent proposition `P` as the
  package fact of the name `name` (Perennial's `isPkgInit`, with `deps` the
  facts it brings along). Perennial's automation then handles it: `wp_start`
  moves the package facts at the front of a precondition to the
  intuitionistic context, and `wp_apply` proves the package-fact conjuncts at
  the front of a callee's precondition from that context, following the
  `deps` of the facts there. A triple that reads package state takes the
  fact at the front of its precondition, and a caller holding that fact, or
  one whose `deps` reach it, calls it without further proof.

  The names are this repository's: they do not name Perennial's facts for
  the real packages, and no typeclass instance is declared, so the fact is
  always the one written in the precondition.

  Checked claims:
  * `pkgFact_persistent`: a package fact is persistent.
  * `pkgFact_access`, `pkgFact_deps`: a package fact gives its proposition
    and its dependencies.
  * `pkgFact_intro`: persistent `deps` and `P` give the package fact.
-/

namespace Perennial
open Iris Iris.BI Iris.ProofMode

section
variable {PROP : Type _} [BI PROP]

/-- **A package fact**: the persistent proposition `P` as Perennial's package-initialisation
fact `isPkgInit` of the name `name`, with the dependencies `deps`. -/
abbrev pkgFact (name : GoString) (deps P : PROP) : PROP :=
  @isPkgInit PROP _ name ⟨deps, P⟩

/-- A package fact is persistent. -/
theorem pkgFact_persistent (name : GoString) (deps P : PROP) :
    Persistent (pkgFact name deps P) :=
  @isPkgInit_pers PROP _ name ⟨deps, P⟩

/-- A package fact gives its proposition. -/
theorem pkgFact_access (name : GoString) (deps P : PROP) : pkgFact name deps P ⊢ P :=
  @isPkgInit_access PROP _ name ⟨deps, P⟩

/-- A package fact gives its dependencies. -/
theorem pkgFact_deps (name : GoString) (deps P : PROP) : pkgFact name deps P ⊢ deps :=
  @isPkgInit_unfold_deps PROP _ name ⟨deps, P⟩

/-- Persistent dependencies `deps` and a persistent proposition `P` give the package fact. -/
theorem pkgFact_intro [BIAffine PROP] (name : GoString) (deps P : PROP) [Persistent deps]
    [Persistent P] :
    deps ∗ P ⊢ pkgFact name deps P := by
  rw [pkgFact, isPkgInit_unfold]
  unfold named
  iintro ⟨#Hd, #HP⟩
  iframe Hd HP

end

end Perennial
