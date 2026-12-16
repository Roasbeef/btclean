import BtcLean.Impl.ISA.X86.VerifyUnlockInputCursor

/-!
  # From the full input count to position zero

  The selected transaction has a valid input, so the nonempty branch
  must run. The writer initializes the loop at position zero and
  remembers its scratch pointer for the output number of each record.

  Checked claims:
  * Execution reaches the actual first comparison at offset 324 with
    the exact version and count as the zero-record prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

/-- The stream through the first j completed method-one records. -/
def inputBytes (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (j : Nat) : List UInt8 :=
  Spend.SerializerInputs.bytes
    (Spend.LegacySigning.modified body i (Spend.LegacyInputs.keyHashScript hash signature size) 1) j

/-- A complete input-count return establishes the ordinary loop,
including the method-one stream through zero inputs. -/
theorem CountWritten.beginInputs
    (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ y, CheckedTrace permissions out y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
      y.mem = loopFrame out.mem hashSP i ∧
      InputCursor tx.body i coin hash signature 0
        (inputBytes tx.body i hash signature size 0) y := by
  have origin := h.inputSource prior limits selected size bound
  obtain ⟨pc, top, count, ctx, index, txPtr, script, fs, df, data⟩ := h.result
  obtain ⟨_, y, path, site, thread, heap, rsp, r15, r14, r3, r13⟩ :=
    loopStart (f := out.flags) (fs := out.fsBase) origin.text.1 origin.text.2
      top index count origin.valid limits.inputs (writable (by decide) (by decide))
  rw [← pc] at path
  have trace : CheckedTrace permissions out y := path
  have frame : Scan.Framed out.mem y.mem (hashSP + 32) 48 := by
    intro a k gap
    rw [heap, loopFrame]
    have slot : DisjointRead (hashSP + 32) 8 a k := by simpa using gap.storeField 0 8 (by decide)
    have offset : DisjointRead (hashSP + 72) 8 a k := gap.storeField 40 8 (by decide)
    exact (slot.read_store ..).trans (offset.read_store ..)
  refine ⟨y, trace, site, heap, origin.after (fun a k gap =>
    frame a k (gap.storeField 4200 48 (by decide))), ?_, ?_, ?_,
    ⟨rsp, r15.trans txPtr, r14, r3.trans script, r13.trans ctx, thread.trans fs,
      trace.direction.trans df⟩, ?_⟩
  · apply (h.inputFlags prior).after
    intro a k _ ptr _ hi
    rw [heap, loopFrame]
    have firstSlot : DisjointRead (hashSP + 32) 8 a k := ptr.storeField 4 8 (by decide)
    have secondSlot : DisjointRead (hashSP + 72) 8 a k := by
      simpa using hi.storeField 0 8 (by decide)
    exact (firstSlot.read_store ..).trans (secondSlot.read_store ..)
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)), h.count]
  · rw [heap, loopFrame, Scan.read_eight]
  rw [inputBytes, ← Core.Legacy.inputPrefix_eq origin.valid]
  exact data.after frame (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
