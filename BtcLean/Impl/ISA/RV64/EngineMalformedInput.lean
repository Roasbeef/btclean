import BtcLean.Impl.ISA.RV64.EngineMalformedImage

/-!
  # The malformed unlocking slice on RV64

  Runtime allocation preserves the original script. Despite a failed
  token read, all byte and opcode accesses have the same bounds as
  they do on the complete path.

  Checked claims:
  * Every malformed script of up to 10,000 bytes in the selected
    unlocking slice supplies the checked parser input.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The selected slice supplies every read by the parser and the
failed token, up to the consensus script size limit. -/
theorem invalid {m : Memory} {bytes : List UInt8} {data : Word}
    (lo : 0x9000 ≤ data.toNat) (hi : data.toNat ≤ 0xc000)
    (contents : ∀ j (hj : j < bytes.length),
      m (data + word j) = bytes[j].toBitVec)
    (bad : ¬Parses bytes) (small : bytes.length ≤ 10000) :
    InvalidInput permissions live m old 0x6000
      data (word bytes.length) bytes := by
  have h := EngineWitness.locking
  have a := h.access
  have bounded : data.toNat + bytes.length ≤ 0x4000000 := by omega
  have len : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have lookup (op : UInt8) : Next.LookupAccess permissions data bytes.length op := by
    obtain ⟨guard, slot, _, table⟩ := Sequence.lookup small op
    exact ⟨guard, slot, readable (bounded.trans (by decide)), table⟩
  refine ⟨⟨a.layout, a.guard, a.guardFrame, a.guardSpill, ?_, ?_, a.separate, a.barrier,
    a.flag, a.flagSpill, fun _ _ => lookup _⟩, ?_, high ((by decide : old.toNat ≤ 0x9000).trans lo)
      bounded, contents, len.ge, by rw [len]; omega, bad⟩
  · exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (le_trans (by decide) lo)),
      a.tables.2⟩
  · exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (le_trans (by decide) lo)),
      a.spill.2⟩
  exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (le_trans (by decide) lo)),
    h.outside.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Malformed
