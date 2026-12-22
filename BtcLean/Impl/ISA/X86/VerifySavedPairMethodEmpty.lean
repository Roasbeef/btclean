import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPair
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEmpty

/-!
  # Both active operands are consumed in the same interpreter

  The caller's conditional backup and two saved register frames
  remain above the delete links and outside the main end pointer.

  Checked claims:
  * The active end returns to the base of the four-slot array.
  * The original caller and complete frame reads survive.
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

open Eval.InlineInsert
variable {ip prev invoke : State}

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}

omit supplied in
/-- Updating the vector end and pushing a delete link preserve
the original verifier, conditional backup and interpreter saves. -/
theorem releasedCaller (release : InputRelease v finish ptr ret n saved t)
    (before : Original flags signature key origin v.mem) :
    Original flags signature key origin t.mem :=
  before.after fun _ _ gap =>
    release.readAt (gap.2.1.storeField 4096 8 (by decide))
      (gap.2.2.2.2.1.storeField 8 8 (by decide))

/-- Both payload releases finish with the main array empty and
the caller's optional saved pair unchanged. -/
structure EmptyPair (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u done t : State) : Prop where
  /-- These are the same operands supplied to the original checker. -/
  start : MethodExit flags hash signature key ptr address array origin target u done
  /-- Both exact release paths are present in their actual order. -/
  via : ∃ first,
    InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778) key.length 3 first ∧
    InputRelease first array ptr (coreAMD64EvalScriptBase + 13830) signature.length 14 t
  /-- The original physical allocation has zero occupied slots. -/
  head : Core.Output.Header t.mem (sp + 1984#64) array array (array + 96#64)
  /-- Both caller frames are live. -/
  caller : Original flags signature key origin t.mem
  /-- The interpreter frame and all external reads remain intact. -/
  reads : ComparedReads done.mem t.mem

/-- The checked helper success with a false result reaches the
second release return with the active array empty. -/
theorem MethodExit.consume
    (h : MethodExit flags hash signature key ptr address array origin target u done)
    (size : hash.length = 20) :
    ∃ t, EmptyPair flags hash signature key ptr address array origin target u done t := by
  obtain ⟨first, one⟩ := h.popKey size
  obtain ⟨t, two⟩ := h.popSignature size one
  exact ⟨t, h, ⟨first, one, two⟩, two.header (one.header h.stack.header),
    releasedCaller two (releasedCaller one h.caller.1),
    fun a k safe => (two.reads.1 a k safe).trans (one.reads.1 _ _ safe),
    fun off k fit => (two.reads.2 off k fit).trans (one.reads.2 _ _ fit)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
