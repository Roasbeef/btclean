import BtcLean.Impl.ISA.RV64.ExecuteSigningProbe

/-!
  # The RV64 miss path into runtime.typeAssert

  Checked claims:
  * A zero first key takes the actual miss branch.
  * The linked call preserves the two arguments and saves +158 in x1.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The cache miss passes the original descriptor and digest pointer
type through the measured trampoline. -/
theorem driverAssert (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (jump : Mapped btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline m)
    (jumpEx : TextAccess p btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline.size)
    (missing : r 9 = 0) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 148, r, m⟩ (fun t =>
      t.pc = btcdRV64TypeAssertBase ∧ t.regs 1 = btcdRV64DoubleHashRawBase + 158 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [missing]
  change CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 154, _, _⟩ _
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64TypeAssertTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
