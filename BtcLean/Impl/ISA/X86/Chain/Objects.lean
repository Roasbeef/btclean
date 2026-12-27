import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.X86.Wide.Access

/-!
  # The objects of Core in the memory of the x86-64 machine

  Core uses the same layout for its objects on both machines. The predicates
  of the RV64 proofs describe the memory of the x86-64 machine if their
  permissions are restricted to canonical addresses.

  Checked claims:
  * `Given.user`: a given range can be read and is never written.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open X86.Wide

variable {p : Permissions} {al : Nat} {r : Word × Nat}

/-- The two facts about a given range in the terms of the x86-64 machine. -/
theorem Given.user (h : Given (user p) al r) : Shown (reads p) al r ∧ Fixed (writes p) r :=
  ⟨h.shown, h.fixed⟩

end BtcLean.Impl.ISA.RV64.Chain
