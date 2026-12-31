import Perennial.Proof.sync.Base

/-!
  # Initialization of Go's sync package

  The translated package and all its dependencies have trivial initial state.

  Checked claims:
  - `syncPkgInit` supplies the package invariant for shared mutexes and Once.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable {GF : BundledGFunctors}

/-- The sync package invariant holds without any client resources. -/
theorem syncPkgInit : ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync := by
  simp only [isPkgInit_unfold, IsPkgInit.isPkgInitDeps, IsPkgInit.isPkgInitDef, named]
  repeat first | isplit | imodintro | itrivial

end Perennial.ShrincsGo
