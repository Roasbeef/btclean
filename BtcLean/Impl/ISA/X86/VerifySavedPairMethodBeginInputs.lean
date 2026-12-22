import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFlags
import BtcLean.Impl.ISA.X86.VerifyUnlockModeStart

/-!
  # The first row of the flagged input serializer

  Use the input source at the actual count return. The first comparison
  has a valid input, the selected offset and the retained version and
  count. No service is needed to enter this loop.

  Checked claims:
  * The checked stores and branch reach comparison +324 with the exact initial cursor.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open private modeCleared from BtcLean.Impl.ISA.X86.VerifyUnlockModeFrame

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s start out : State}
  {tx : Tx} {i : Nat} {coin : Coin} {scratch : Memory}
  {first second : Memory}

/-- A complete input-count return establishes the regular loop,
including the version and count before the first row. -/
theorem MethodWritten.beginInputs
    (h : ModeCountWritten method tx i hash signature
      s start out first second)
    (prior : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (src : InputSource tx.body i coin hash signature out.mem)
    (size : hash.length = 20) :
    ∃ y, CheckedTrace permissions out y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
      y.mem = loopFrame (countReady out.mem hashSP method) hashSP i ∧
      readLE y.mem (hashSP + 72) 8 = word (104 * i) ∧
      ModeCursor method tx.body i coin hash signature 0
        (modeBytes method tx.body i hash signature size 0) y := by
  obtain ⟨pc, top, count, ctx, index, txPtr, script, fs, df, data⟩ := h.result
  obtain ⟨_, y, path, site, thread, heap, rsp, r15, r14, r3, r13⟩ :=
    modeStart (f := out.flags) (fs := out.fsBase) src.text.1 src.text.2
      top index count src.valid src.limits.inputs (writable (by decide) (by decide))
  rw [← pc] at path
  have trace : CheckedTrace permissions out y := path
  have frame : Scan.Framed out.mem y.mem (hashSP + 28) 52 := by
    intro a k gap
    rw [heap, loopFrame]
    have slot : DisjointRead (hashSP + 32) 8 a k := gap.storeField 4 8 (by decide)
    have offset : DisjointRead (hashSP + 72) 8 a k := gap.storeField 44 8 (by decide)
    rw [slot.read_store, offset.read_store, countReady]
    split
    · have ctl : DisjointRead (hashSP + 28) 4 a k := by
        simpa using gap.storeField 0 4 (by decide)
      exact ctl.read_store ..
    rfl
  refine ⟨y, trace, site, heap, ?_, src.after (fun a k gap =>
    frame a k (gap.storeField 4196 52 (by decide))), ?_, ?_, ?_,
    ⟨rsp, r15.trans txPtr, r14, r3.trans script, r13.trans ctx, thread.trans fs,
      trace.direction.trans df⟩, ?_⟩
  · have avoid : DisjointRead (hashSP + 32) 8 (hashSP + 72) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [heap, loopFrame, avoid.read_store, Scan.read_eight]
  · apply (prior.inputFlags h).after
    intro a k _ ptr _ hi
    rw [heap, loopFrame]
    have firstSlot : DisjointRead (hashSP + 32) 8 a k := ptr.storeField 4 8 (by decide)
    have secondSlot : DisjointRead (hashSP + 72) 8 a k := by
      simpa using hi.storeField 0 8 (by decide)
    rw [firstSlot.read_store, secondSlot.read_store, countReady]
    split
    · have ctl : DisjointRead (hashSP + 28) 4 a k := by
        simpa using ptr.storeField 0 4 (by decide)
      exact ctl.read_store ..
    rfl
  · have firstSlot : DisjointRead (hashSP + 32) 8 (hashSP + 28) 4 :=
      separate (by decide) (by decide) (by decide)
    have secondSlot : DisjointRead (hashSP + 72) 8 (hashSP + 28) 4 :=
      separate (by decide) (by decide) (by decide)
    rw [heap, loopFrame, firstSlot.read_store, secondSlot.read_store, countReady,
      Core.Legacy.inputCount]
    split
    · exact Btcd.RiscV.readLE_store32 ..
    exact h.fullCount (by assumption)
  · rw [heap, loopFrame, Scan.read_eight]
  rw [modeBytes, ← Core.Legacy.inputPrefix_eq src.valid]
  exact data.after frame (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
