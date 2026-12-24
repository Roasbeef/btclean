import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullPayload
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReads

/-!
  # The complete RV64 builder result on a null signature

  The two measured moves both have count zero. The inline script [0]
  is the nonempty search pattern for FindAndDelete. No payload buffer
  is allocated for either the source signature or the pattern.

  Checked claims:
  * The checked builder reaches the caller with both scripts in memory.
  * All writes are in the caller's private helper frames.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

/-- The only two builder services are zero-count suffix moves with
the measured source, destination and return links. -/
def NullBuildPath (t out : State) : Prop :=
  ∃ first y back,
    ZeroMove (coreRV64PrevectorInsertBase + 76) insertFrame pushObject (pushObject + 1)
      t first ∧ Returns permissions first (· = y) ∧
    ZeroMove (coreRV64BuildSignatureScriptBase + 138) builderFrame (pushObject + 1)
      (pushObject + 1) y back ∧ Returns permissions back (· = out)

/-- Reads outside both regions still observe the original locking script. -/
theorem BuilderReads.locking (h : BuilderReads m heap)
    (src : Core.ScriptRange m (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172]))) :
    Core.ScriptRange heap (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
  apply src.after
  intro i hi
  have lt : i < 25 :=
    hi.trans_eq (Nat.add_left_cancel (src.span.symm.trans (by decide)))
  have low : DisjointRead insertFrame 192 (checkFrame + 56) 25 := away (by decide)
  have high : DisjointRead pushObject 32 (checkFrame + 56) 25 := away (by decide)
  have eq := h _ _ (low.field i 1 lt) (high.field i 1 lt)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The builder leaves both version and length fields of the script code unchanged. -/
theorem BuilderReads.lengths (h : BuilderReads m heap) (len : CheckLengths m) :
    CheckLengths heap :=
  ⟨(h _ _ (away (by decide)) (away (by decide))).trans len.1,
    (h _ _ (away (by decide)) (away (by decide))).trans len.2⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder returns an inline OP_0 search object, preserves the
locking script and restores the caller's live arguments. -/
structure NullBuilt (hash : List UInt8) (array : Word) (t out : State) (bits : Word) : Prop where
  /-- The two services occur between linked instructions and returns. -/
  path : NullBuildPath t out
  /-- The linked continuation calls the deletion routine. -/
  pc : out.pc = coreRV64EvalCheckSigBase + 388
  /-- The builder returns its script object. -/
  object : out.regs 10 = pushObject
  /-- The first script and the measured pattern are ready for deletion. -/
  inputs : DeleteInputs hash [] pushObject out.mem
  /-- The caller has the original checker arguments. -/
  live : CheckLive array out.regs bits
  /-- Both fixed registers retain the helper-entry values. -/
  globals : GlobalRegs t.regs out.regs
  /-- The saved caller frame is intact. -/
  saved : CheckSaved t.regs out.mem
  /-- The original base script version remains zero. -/
  version : readLE out.mem (checkFrame + 20) 4 = 0
  /-- All writes remain below the interpreter. -/
  frame : Framed t.mem out.mem deleteScratch 576

/-- The measured builder returns OP_0 for the two null input pointers. -/
theorem NullSigCall.build (call : NullSigCall hash key address array s t bits)
    (size : hash.length = 20) : ∃ out, NullBuilt hash array t out bits := by
  obtain ⟨b, built⟩ := call.builder size
  obtain ⟨z, entered⟩ := built.insert call size
  obtain ⟨y, inserted, head⟩ := built.marker entered size
  obtain ⟨v, branch⟩ := built.capacity call head size
  obtain ⟨out, body⟩ := built.payload entered head branch size
  obtain ⟨count, script⟩ := nullPayloadScript body branch head.inlineBytes
  have frame := body.frame (by decide)
  have image := body.image (head.image.trace branch.trace)
  have reads : BuilderReads b.mem out.mem :=
    head.reads.trans fun a k _ gap => (frame _ _ gap).trans (by rw [branch.mem])
  have scratch : Framed t.mem out.mem deleteScratch 576 :=
    fun a k gap => (reads a k (gap.storeField 144 192 (by decide))
      (gap.storeField 424 32 (by decide))).trans (built.scratch a k gap)
  have lengths := reads.lengths built.lengths
  obtain ⟨first, move, ret⟩ := inserted.path
  obtain ⟨back, ready, written⟩ := body
  have suffix := ready.call.prepend branch.trace
  refine ⟨out, ⟨first, y, back, move.prepend (built.trace.trans entered.trace), ret, ?_,
    written.path⟩, written.back.1.trans built.call.2, written.back.2.2,
    ⟨image, (scratch _ _ (away (by decide))).trans call.guard, lengths.2,
      reads.locking built.code, count, script⟩, built.liveRegs.restored written.back.2.1,
    GlobalRegs.trans built.globals (GlobalRegs.of_restored written.back.2.1),
    reads.saved built.saved, lengths.1, scratch⟩
  simpa only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using suffix

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
