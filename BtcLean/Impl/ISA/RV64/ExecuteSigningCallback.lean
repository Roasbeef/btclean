import BtcLean.Impl.ISA.RV64.ExecuteSigningAssert

/-!
  # The RV64 double-hash callback

  Checked claims:
  * The call uses the loaded closure and receiver.
  * The indirect JALR preserves the writer table and links at +176.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The miss continuation skips the cache-hit load, reads the closure
and its entry point, and enters the callback with the returned table
and the saved digest address. -/
theorem driverCallback {ptr : Word}
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (arg : DataAccess p.readable (sp + 144) 8) (read : DataAccess p.readable ptr 8)
    (obj : DataAccess p.readable (sp + 96) 8)
    (top : r 2 = sp) (saved : readLE m (sp + 144) 8 = ptr)
    (action : readLE m ptr 8 = btcdRV64CalcSignatureHashFuncBase) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 158, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashFuncBase ∧ t.regs 1 = btcdRV64DoubleHashRawBase + 176 ∧
      t.regs 26 = ptr ∧ t.regs 10 = r 10 ∧ t.regs 11 = readLE m (sp + 96) 8 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rv_block mapped
  rw [top, saved, action]
  exact ⟨arg, read, obj, _, .refl, rfl, rfl, rfl, rfl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
