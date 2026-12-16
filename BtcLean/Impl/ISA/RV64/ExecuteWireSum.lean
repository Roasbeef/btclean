import BtcLean.Impl.ISA.RV64.ExecuteWireTagDone

/-!
  # The linked RV64 incremental Sum call

  Checked claims:
  * The retained pointer and an empty prefix reach Sum at the real trampoline target.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The driver calls Sum with the stored digest and no prefix.
The linked trampoline leaves the original +188 continuation intact. -/
theorem wireSum
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (stub : Mapped btcdRV64ShaSumTrampolineBase btcdRV64ShaSumTrampoline m)
    (access : TextAccess p btcdRV64ShaSumTrampolineBase btcdRV64ShaSumTrampoline.size)
    (read : DataAccess p.readable (r 2 + 96) 8) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 176, r, m⟩ (fun t =>
      t.pc = btcdRV64ShaSumBase ∧ t.regs 1 = btcdRV64DoubleHashRawBase + 188 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (r 2 + 96) 8 ∧
      t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.regs 13 = 0 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  change CheckedArrives p ⟨btcdRV64ShaSumTrampolineBase, _, _⟩ _
  rv_block stub
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
