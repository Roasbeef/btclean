import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadInline

/-!
  # The helper after the RV64 signature builder

  The signature object and original locking script coexist on the
  helper's stack. The next check uses their separate ranges.

  Checked claims:
  * The two builder regions preserve the original lengths and saved words.
  * The inline signature path preserves the linked image.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifySequenceFixture (live)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)
open Core.SequencePool (reader)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper has its original operands and the exact CScript for
FindAndDelete at the instruction after the builder returns. -/
structure AtPush (hash signature key : List UInt8) (ptr address array data : Word)
    (t b out : State) : Prop where
  /-- The return reaches the actual continuation of this call. -/
  pc : out.pc = coreRV64EvalCheckSigBase + 388
  /-- The helper recovers its registers and receives the second script. -/
  regs : GetOp.Restored b.regs out.regs ∧ out.regs 10 = pushObject
  /-- The size and data address agree with the canonical push. -/
  object : Core.Storage out.mem pushObject data (Script.pushEncoding signature).length
  /-- The script bytes are the canonical push of the original signature. -/
  script : Core.ScriptRange out.mem data (data + word (Script.pushEncoding signature).length)
    (Script.pushEncoding signature)
  /-- The original locking program remains in the first script. -/
  locking : Core.ScriptRange out.mem (checkFrame + 56) (checkFrame + 81)
    (118 :: 169 :: 20 :: (hash ++ [136, 172]))
  /-- The signature version and original locking length are unchanged. -/
  lengths : CheckLengths out.mem
  /-- The helper's saved registers and guard survive the builder call. -/
  saved : CheckSaved t.regs out.mem
  /-- The stack still owns both inputs and its reader allocation. -/
  store : Store permissions live out.mem (sp + 56) [(ptr, signature), (address, key)] array 4
    (reader 20) 20
  /-- The original linked image remains available. -/
  image : ImageAt hash out.mem

omit supplied in
/-- The builder's two stack regions avoid the helper's saved registers. -/
theorem BuilderReads.saved (h : BuilderReads m heap) (saved : CheckSaved r m) :
    CheckSaved r heap := by
  unfold BuilderReads at h
  simpa (disch := exact away (by decide)) only [CheckSaved, h] using saved

omit supplied in
/-- The signature version and locking script length are outside both
regions written by the inline builder. -/
theorem BuilderReads.lengths (h : BuilderReads m heap) (len : CheckLengths m) :
    CheckLengths heap :=
  ⟨(h _ _ (away (by decide)) (away (by decide))).trans len.1,
    (h _ _ (away (by decide)) (away (by decide))).trans len.2⟩

/-- The inline path consists of checked instructions and one
memory-preserving service response, so the linked bytes survive. -/
theorem InlinePayload.image (h : InlinePayload r ptr n v w) (image : ImageAt hash v.mem) :
    ImageAt hash w.mem := by
  obtain ⟨back, ready, written⟩ := h
  obtain ⟨pre, out, run, _, last, rfl⟩ := written.path
  exact (ready.call.image image).trace (run.tail last)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
