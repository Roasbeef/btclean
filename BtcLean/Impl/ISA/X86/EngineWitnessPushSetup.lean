import BtcLean.Impl.ISA.X86.EngineWitnessPushMemory
import BtcLean.Impl.ISA.X86.EngineParseInput

/-!
  # Parser access for both AMD64 push fixture slices

  Next can spill the selected opcode record forty bytes below the
  parser frame. The spill needs the same access and separation as
  the existing link slot, including on an empty first script.

  Checked claims:
  * The constructor's allocations and all live reads outside its
    frame miss both tokenizer spills.
  * The nil unlocking script and both locking pushes have valid
    parser inputs, with the exact script bytes in caller memory.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live outside low separate)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 16384

/-- The two allocated objects also miss the record slot. -/
theorem clear :
    ∀ vm pair t, ViaPair permissions live respond old 0 vm pair regs .unknown memory t →
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
  intro vm pair t path
  obtain ⟨engine, scripts⟩ := apart vm pair t path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  exact ⟨⟨engine, separate (by decide) (by decide) (by decide)⟩,
    ⟨scripts, separate (by decide) (by decide) (by decide)⟩⟩

/-- All original live reads outside the constructor also miss the
parser frame and both nested spills. -/
theorem free : StackClearAt true live old :=
  fun a n held sep => ⟨stackClear a n held sep, outside (by decide) (by decide) held sep⟩

private theorem away {a data : Word} {n len : Nat} (lo : 0x7000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x9000) (fit : data.toNat + len ≤ 0x7000) :
    OutsideTables a n data len btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine ⟨separate (by omega) (by omega) (.inr (fit.trans lo)), ?_, ?_, ?_⟩
  all_goals exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

private theorem parsing {data cap : Word} {code : List UInt8}
    (fit : data.toNat + code.length ≤ 0x7000) (size : code.length ≤ cap.toNat)
    (limit : cap.toNat < 2 ^ 63)
    (contents : ∀ i (hi : i < code.length), memory (data + word i) = code[i].toBitVec)
    (valid : Spend.Parses code) :
    ParseInput permissions live memory old (regs 14) data cap code := by
  have h := EngineWitness.unlocking.access
  refine ⟨⟨⟨h.layout, h.guard, h.guardFrame, h.guardSpill, away (by decide) (by decide) fit,
    away (by decide) (by decide) fit, h.separate, h.barrier, h.flag, h.flagSpill, ?_⟩,
    ⟨writable (by decide) (by decide), readable (by decide)⟩,
    separate (by decide) (by decide) (by decide), away (by decide) (by decide) fit,
    separate (by decide) (by decide) (by decide)⟩, away (by decide) (by decide) fit,
    low fit, contents, size, limit, valid⟩
  intro i hi
  refine ⟨readable (by decide), readable (by decide), readable (fit.trans (by decide)),
    readable ?_⟩
  have bound := code[i].toBitVec.isLt
  rw [record, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_setWidth_of_le (by decide), show (32 : Word).toNat = 32 from rfl,
    show (24 : Word).toNat = 24 from rfl]
  have whereAt : btcdAMD64OpcodesBase.toNat ≤ 0x4000000 := by decide
  omega

/-- The nil scriptSig needs no script bytes. -/
theorem unlocking : ParseInput permissions live memory old (regs 14) entry.script entry.cap [] :=
  parsing (by decide) (by decide) (by decide) (by simp) Spend.parses_nil

/-- The two complete pushes use a five-byte locking slice. -/
theorem locking :
    ParseInput permissions live memory old (regs 14) (regs 0) (regs 1) Spend.PushExample.bytes :=
  parsing (by decide) (by decide) (by decide)
    (Spend.PushExample.script ordered) Spend.PushExample.seq.parses

end BtcLean.Impl.ISA.X86.EngineWitness.Push
