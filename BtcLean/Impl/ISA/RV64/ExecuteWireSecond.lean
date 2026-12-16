import BtcLean.Impl.ISA.RV64.ExecuteWireSum

/-!
  # The linked RV64 second SHA-256 call

  Checked claims:
  * The next call forwards the complete slice returned by Sum, with a distinct driver link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The direct call and trampoline use x10 through x12 unchanged,
so the second SHA operation reads the slice returned by the first. -/
theorem wireSecond
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (stub : Mapped btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline m)
    (access : TextAccess p btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 188, r, m⟩ (fun t =>
      t.pc = btcdRV64Sha256Base ∧ t.regs 1 = btcdRV64DoubleHashRawBase + 192 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64Sha256TrampolineBase, _, _⟩ _
  rv_block stub
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
