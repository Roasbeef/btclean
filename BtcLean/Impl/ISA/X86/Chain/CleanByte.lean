import BtcLean.Impl.ISA.RV64.Chain.ReorgPath

/-!
  # The test of a status byte on x86-64

  Checked claims:
  * `clean_byte`: the test of the low byte of a register finds an invalid block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (Clean)

/-- The two bits for invalid blocks are in the low byte. -/
theorem clean_byte {m : Memory} {a : Word} :
    BitVec.setWidth 8 (readLE m (a + 112#64) 1) &&& 12#8 = 0#8 ↔ Clean m a := by
  rw [Clean]
  generalize readLE m (a + 112#64) 1 = x
  constructor <;> intro h <;> bv_decide

end BtcLean.Impl.ISA.X86.Chain
