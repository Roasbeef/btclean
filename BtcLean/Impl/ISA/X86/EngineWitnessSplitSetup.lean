import BtcLean.Impl.ISA.X86.EngineWitnessSplitMemory
import BtcLean.Impl.ISA.X86.EngineWitnessPushSetup

/-!
  # Parser access to two distinct AMD64 btcd scripts

  The constructor parses both slices with the same nested spill
  frame. Both sit above that frame and below the pinned images.

  Checked claims:
  * The engine and slice pair avoid the parser frame and nested spills.
  * For each supplied script, all in-bounds byte and opcode-record reads
    use the installed bytes and the actual capacity.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {tokens : List Script.Token}

/-- Both allocated objects avoid the two spills in the Next frame,
independently of the input bytes and code loaded by the caller. -/
theorem clearAt {m : Memory} {r : Nat → Word} :
    ∀ vm pair t, ViaPair permissions live respond old 0 vm pair r .unknown m t →
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
  intro vm pair t path
  obtain ⟨engine, scripts⟩ := apart vm pair t path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  exact ⟨⟨engine, separate (by decide) (by decide) (by decide)⟩,
    ⟨scripts, separate (by decide) (by decide) (by decide)⟩⟩

/-- Both returned objects avoid the parser frame and the two Next spills. -/
theorem clear :
    ∀ vm pair t, ViaPair permissions live respond old 0 vm pair (regs i pk) .unknown
      (memory i count sig pk) t → ClearAt true old vm 440 ∧ ClearAt true old pair 48 :=
  clearAt

private theorem away {a data : Word} {n len : Nat} (hi : a.toNat + n ≤ 0x9000)
    (lo : 0x9000 ≤ data.toNat) (bound : data.toNat + len ≤ 0x4000000) :
    OutsideTables a n data len btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine ⟨separate (by omega) (by omega) (.inl (hi.trans lo)), ?_, ?_, ?_⟩
  all_goals exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

/-- A fully parsable script at either caller address supplies the
reader's complete input, including each record lookup. -/
theorem parsed {m : Memory} {bytes : List UInt8} {data : Word}
    (lo : 0x9000 ≤ data.toNat) (hi : data.toNat ≤ 0xc000)
    (contents : ∀ j (hj : j < bytes.length),
      m (data + word j) = bytes[j].toBitVec)
    (seq : Parses bytes) (small : bytes.length ≤ 10000) :
    ParseInput permissions live m old 0x6000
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
    high (le_trans (by decide) lo) range, contents, size.ge, ?_, seq⟩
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

/-- The selected input points to its represented unlocking slice. -/
theorem unlocking (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (seq : PushSequence sig tokens) :
    ParseInput permissions live (memory i count sig pk) old (regs i pk 14)
      (entry valid fit sigSmall pkSmall).script (entry valid fit sigSmall pkSmall).cap sig :=
  parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking (ordered valid fit sigSmall pkSmall)) seq.parses sigSmall

/-- The locking slice passed in registers has its own length and bytes. -/
theorem locking (ok : Segment.ordered 0 (parts i count sig pk) = true)
    (seq : PushSequence pk tokens) (small : pk.length ≤ 10000) :
    ParseInput permissions live (memory i count sig pk) old (regs i pk 14)
      (regs i pk 0) (regs i pk 1) pk :=
  parsed (data := 0x9000) (by decide) (by decide) (SplitFixture.locking ok) seq.parses small

end BtcLean.Impl.ISA.X86.EngineWitness.Split
