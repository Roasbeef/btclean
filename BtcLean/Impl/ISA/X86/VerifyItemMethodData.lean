import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingRoute
import BtcLean.Impl.ISA.X86.VerifyItemCheckerData
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodData
import BtcLean.Impl.ISA.X86.VerifyItemCheckerBoolean

/-!
  # The loaded checker arguments after both encoding checks with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * Both encoding calls preserve the script and receiver fields.
  * The two original operands and initialized result are readable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

/-- The checked encoding calls modify only the retired scan area
and the four-byte local spill after FindAndDelete returns. -/
theorem ItemEncodingReady.methodReads
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first)
    (run : ItemEncodingSuccess flags signature key ptr address array first signed result) :
    EncodingReads out.mem result.mem := by
  intro a k gap spill
  exact (run.reads a k (gap.storeField 96 192 (by decide))).trans (h.reads a k gap spill)

/-- The active script still holds the exact post-deletion program
at the successful key encoding return. -/
theorem ItemEncodingReady.methodScript
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first)
    (run : ItemEncodingSuccess flags signature key ptr address array first signed result)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    let code := findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)
    Core.Storage result.mem scriptCode scriptCode code.length ∧
      Core.ScriptRange result.mem scriptCode (scriptCode + word code.length) code := by
  have ret := h.returned.result
  have reads := h.methodReads run
  have low : DisjointRead findScratch 288 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (helperSP + 8) 4 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  dsimp only
  constructor
  · unfold Core.Storage
    rw [reads (scriptCode + 28) 4 (low.field 28 4 (by decide))
        (spill.field 28 4 (by decide)),
      reads scriptCode 8 (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact ret.storage
  apply ret.script.after
  intro i hi
  rw [Spend.keyHashDeletion_length size limit] at hi
  have byte := reads _ _ (low.field i 1 (by omega)) (spill.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at byte
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) byte

/-- The flagged key check leaves both vectors, script, receiver,
version and initialized Boolean available for the virtual method. -/
theorem ItemEncodingReady.methodData
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first)
    (run : ItemEncodingSuccess flags signature key ptr address array first signed result)
    (src : Source hash result.mem)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ItemCheckerData hash signature key array ptr address result.mem := by
  obtain ⟨storage, script⟩ := h.methodScript run size limit
  obtain ⟨_, _, _, built⟩ := h.returned.scan.built
  have after := h.methodReads run
  have before := h.returned.writes
  unfold EncodingReads at after
  unfold FindWrites at before
  refine ⟨src, run.stack, storage, script, ?_, ?_⟩
  all_goals simp (disch := first | apply separate <;> decide | fail) only [after, before]
  · exact built.pushed.mode
  exact built.pushed.initial

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
