import BtcLean.Impl.ISA.X86.EngineWitnessSequenceMemory
import BtcLean.Impl.ISA.X86.EngineWitnessPushSetup

/-!
  # Parser access for an indexed AMD64 push sequence

  Put the entire locking slice above the parser, including its two
  nested spill slots. A byte may be a payload or length field, so
  show that all 256 possible opcode-record reads are available.

  Checked claims:
  * The original nil unlocking input requires no byte reads.
  * Every offset in the locking script has the required access
    and sees the original byte, with the actual script capacity.
  * Both allocated objects avoid all parser slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

/-- Both returned objects avoid the parser frame and the two Next spills. -/
theorem clear :
    ∀ vm pair t, ViaPair permissions live respond old 0 vm pair (regs i bytes) .unknown
      (memory i count bytes) t → ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
  intro vm pair t path
  obtain ⟨engine, scripts⟩ := apart vm pair t path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  exact ⟨⟨engine, separate (by decide) (by decide) (by decide)⟩,
    ⟨scripts, separate (by decide) (by decide) (by decide)⟩⟩

/-- The selected nil scriptSig has the same access as the original empty slice. -/
theorem unlocking (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) :
    ParseInput permissions live (memory i count bytes) old (regs i bytes 14)
      (entry valid fit small).script (entry valid fit small).cap [] :=
  ⟨Push.unlocking.access, Push.unlocking.outside, Push.unlocking.backing,
    by simp, Push.unlocking.fits, Push.unlocking.limit, parses_nil⟩

private theorem away {a : Word} {n len : Nat} (hi : a.toNat + n ≤ 0x9000)
    (small : len ≤ 10000) :
    OutsideTables a n 0x9000 len btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine ⟨separate (by omega) ?_ (.inl hi), ?_, ?_, ?_⟩
  · change 0x9000 + len ≤ 2 ^ 64
    omega
  all_goals exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

/-- The full encoded script and every opcode lookup are readable.
All pushes parse and each slice has the exact capacity supplied by the caller. -/
theorem locking (ok : Segment.ordered 0 (parts i count bytes) = true)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000) :
    ParseInput permissions live (memory i count bytes) old (regs i bytes 14)
      (regs i bytes 0) (regs i bytes 1) bytes := by
  change ParseInput permissions live (memory i count bytes) old 0x6000 0x9000
    (word bytes.length) bytes
  have h := EngineWitness.unlocking.access
  have range : (0x9000 : Word).toNat + bytes.length ≤ 0x4000000 := by
    change 0x9000 + bytes.length ≤ 0x4000000
    omega
  have size : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨⟨h.layout, h.guard, h.guardFrame, h.guardSpill, away (by decide) small,
    away (by decide) small, h.separate, h.barrier, h.flag, h.flagSpill, ?_⟩,
    ⟨writable (by decide) (by decide), readable (by decide)⟩,
    separate (by decide) (by decide) (by decide), away (by decide) small,
    separate (by decide) (by decide) (by decide)⟩, away (by decide) small,
    high (by decide) range, SequenceFixture.script ok, size.ge, ?_, seq.parses⟩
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

end BtcLean.Impl.ISA.X86.EngineWitness.Sequence
