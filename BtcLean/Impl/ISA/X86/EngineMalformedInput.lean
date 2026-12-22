import BtcLean.Impl.ISA.X86.EngineMalformedImage

/-!
  # The malformed unlocking slice on x86-64

  Runtime allocation preserves the original script. Despite a failed
  token read, all byte and opcode accesses have the same bounds as
  they do on the complete path.

  Checked claims:
  * Every malformed script of up to 10,000 bytes in the selected
    unlocking slice supplies the checked parser input.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

private theorem away {a data : Word} {n len : Nat} (hi : a.toNat + n ≤ 0x9000)
    (lo : 0x9000 ≤ data.toNat) (bound : data.toNat + len ≤ 0x4000000) :
    OutsideTables a n data len btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine ⟨separate (by omega) (by omega) (.inl (hi.trans lo)), ?_, ?_, ?_⟩
  all_goals exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

/-- The selected slice supplies every read by the parser and the
failed token, up to the consensus script size limit. -/
theorem invalid {m : Memory} {bytes : List UInt8} {data : Word}
    (lo : 0x9000 ≤ data.toNat) (hi : data.toNat ≤ 0xc000)
    (contents : ∀ j (hj : j < bytes.length),
      m (data + word j) = bytes[j].toBitVec)
    (bad : ¬Parses bytes) (small : bytes.length ≤ 10000) :
    InvalidInput permissions live m old 0x6000
      data (word bytes.length) bytes := by
  have h := EngineWitness.unlocking.access
  have range : data.toNat + bytes.length ≤ 0x4000000 := by omega
  have size : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨⟨h.layout, h.guard, h.guardFrame, h.guardSpill, away (by decide) lo range,
    away (by decide) lo range, h.separate, h.barrier, h.flag, h.flagSpill, ?_⟩,
    ⟨writable (by decide) (by decide), readable (by decide)⟩,
    separate (by decide) (by decide) (by decide), away (by decide) lo range,
    separate (by decide) (by decide) (by decide)⟩, away (by decide) lo range,
    high (le_trans (by decide) lo) range, contents, size.ge, ?_, bad⟩
  · intro j hj
    refine ⟨readable (by decide), readable (by decide), readable (range.trans (by decide)),
      readable ?_⟩
    have bound := bytes[j].toBitVec.isLt
    rw [record, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth_of_le (by decide), show (32 : Word).toNat = 32 from rfl,
      show (24 : Word).toNat = 24 from rfl]
    have whereAt : btcdAMD64OpcodesBase.toNat ≤ 0x4000000 := by decide
    omega
  · omega

end BtcLean.Impl.ISA.X86.EngineWitness.Malformed
