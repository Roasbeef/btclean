import BtcLean.Impl.ISA.RV64.VerifyKeyHashVectorCount
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualImage

/-!
  # RV64 constants used by the legacy hash routine

  The two multipliers come from read-only data. The pointer used in
  the exceptional SINGLE case comes from the checked relative relocation.

  Checked claims:
  * The transaction size calculations read the two linked inverse words.
  * The relocated pointer names exactly the 32 bytes of the legacy constant.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequenceFixture (imageIndex)

set_option maxRecDepth 32768

variable [supplied : Core.CallerMemory (BitVec 64)] {script : List UInt8} {m : Memory}

/-- The input count multiplier is the linked inverse of thirteen. -/
theorem ScriptImage.inverseThirteen (h : ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m coreRV64InverseThirteenBase 8 = 0x4ec4ec4ec4ec4ec5 := by
  have seen : Text.Mapped coreRV64InverseThirteenBase coreRV64InverseThirteen m :=
    h.mapped size (imageIndex coreRV64InverseThirteenBase) rfl (by decide)
  simp only [readLE]
  rw [seen 0 (by decide), seen 1 (by decide), seen 2 (by decide), seen 3 (by decide),
    seen 4 (by decide), seen 5 (by decide), seen 6 (by decide), seen 7 (by decide)]
  rfl

/-- The output count multiplier is the linked inverse of five. -/
theorem ScriptImage.inverseFive (h : ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m coreRV64InverseFiveBase 8 = 0xcccccccccccccccd := by
  have seen : Text.Mapped coreRV64InverseFiveBase coreRV64InverseFive m :=
    h.mapped size (imageIndex coreRV64InverseFiveBase) rfl (by decide)
  simp only [readLE]
  rw [seen 0 (by decide), seen 1 (by decide), seen 2 (by decide), seen 3 (by decide),
    seen 4 (by decide), seen 5 (by decide), seen 6 (by decide), seen 7 (by decide)]
  rfl

/-- The SINGLE source pointer resolves to the actual little-endian
constant one, with all thirty-one trailing bytes present. -/
theorem ScriptImage.legacyOne (h : ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneBase ∧
    Core.ScriptRange m coreRV64LegacyOneBase (coreRV64LegacyOneBase + 32)
      Script.Sighash.one.bytes := by
  have seen : Text.Mapped coreRV64LegacyOneBase coreRV64LegacyOne m :=
    h.mapped size (imageIndex coreRV64LegacyOneBase) rfl (by decide)
  have slot : readLE m coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneTarget :=
    h.field size rfl (by decide)
  refine ⟨slot.trans (by decide), ?_⟩
  have bytes : coreRV64LegacyOne = (Script.Sighash.one.bytes.map UInt8.toBitVec).toArray := by
    rw [Script.Sighash.one_bytes]
    decide
  rw [bytes] at seen
  refine ⟨by rw [Script.Sighash.one_bytes]; rfl, by rw [Script.Sighash.one_bytes]; decide, ?_⟩
  intro j hj
  have byte := seen j (by simpa using hj)
  rw [getElem!_pos _ _ (by simpa using hj), List.getElem_toArray, List.getElem_map] at byte
  exact byte

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
