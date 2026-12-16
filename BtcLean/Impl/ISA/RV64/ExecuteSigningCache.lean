import BtcLean.Impl.ISA.RV64.Acquire
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # The measured RV64 acquire in the signing driver

  Checked claims:
  * Two linked instructions form the assertion descriptor address.
  * The only following instruction is LR.D.AQ into x5 from x10.
  * The single-hart read leaves the byte snapshot unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The driver materializes the installed assertion descriptor in x10
and reaches the four-byte acquire site without a memory access. -/
theorem driverAssertion (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 100, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 108 ∧ t.regs 10 = btcdRV64WriterAssertBase ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped 108
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

/-- The acquired value is the eight-byte cache pointer at x10.
This is the single-hart integer effect under aligned read access.
Its reservable RAM interpretation is checked separately against Sail. -/
theorem driverAcquire (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (descriptor : r 10 = btcdRV64WriterAssertBase)
    (read : DataAccess p.readable btcdRV64WriterAssertBase 8) :
    let s : State := ⟨btcdRV64DoubleHashRawBase + 108, r, m⟩
    decodeAt btcdRV64DoubleHashRaw 108 = some (.lrDaq 5 10, 4) ∧
      CheckedStep p s (execute (.lrDaq 5 10) 4 s) ∧
      execute (.lrDaq 5 10) 4 s =
        ⟨btcdRV64DoubleHashRawBase + 112,
          put r 5 (readLE m btcdRV64WriterAssertBase 8), m⟩ := by
  intro s
  obtain ⟨allowed, effect⟩ := acquire_effect s p 10 5
  have src : reg s.regs 10 = btcdRV64WriterAssertBase := descriptor
  rw [src] at allowed effect
  refine ⟨writer_acquire.2, checked_of_decodeAt mapped ex.2 (by decide) writer_acquire.2
    (allowed.symm ▸ read), ?_⟩
  exact effect

end BtcLean.Impl.ISA.RV64.Execute
