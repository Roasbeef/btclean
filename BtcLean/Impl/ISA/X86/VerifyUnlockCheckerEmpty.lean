import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerPair

/-!
  # The empty stack after consuming both CHECKSIG inputs

  Neither release changes the array allocation or capacity. The
  main stack temporarily owns four slots with no occupied entries.

  Checked claims:
  * The two concrete replies advance to +13830 with an empty
    stack, the earlier result byte and both caller frames.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- A checked input release changes the occupied end and retains both
other header words despite the pushed link below the frame. -/
theorem InputRelease.header (release : InputRelease v finish ptr ret n saved t)
    {previous : Word}
    (before : Core.Output.Header v.mem (sp + 1984#64) array previous (array + 96#64)) :
    Core.Output.Header t.mem (sp + 1984#64) array finish (array + 96#64) := by
  have link : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have base : DisjointRead (sp + 1984#64 + 8) 8 (sp + 1984#64) 8 :=
    separate (by decide) (by decide) (by decide)
  have limit : DisjointRead (sp + 1984#64 + 8) 8 (sp + 1984#64 + 16) 8 :=
    separate (by decide) (by decide) (by decide)
  rw [release.mem, Eval.Equal.popped]
  apply Core.Output.Header.after _ (fun i hi => (link.field i 8 hi).read_store _ _)
  exact ⟨(base.read_store _ _).trans before.1, Btcd.RiscV.readLE_store64 _ _ _,
    (limit.read_store _ _).trans before.2.2⟩

/-- Both original return frames are untouched by the header update and link. -/
theorem InputRelease.caller (release : InputRelease v finish ptr ret n saved t)
    (before : Caller v.mem) : Caller t.mem :=
  before.after fun _ _ _ scratch _ stack _ =>
    release.readAt (scratch.storeField 4096 8 (by decide)) (stack.storeField 8 8 (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The public key was deleted before the signature. The empty stack
and false result are ready for the next branch in EvalScript. -/
structure ConsumedInputs (hash signature key : List UInt8) (ptr address array : Word)
    (v u done t : State) (copy : CheckerCopy := none)
    (deep : Bool := false) : Prop where
  /-- These are the same operands supplied to the original checker. -/
  start : CheckerExit hash signature key ptr address array v u done copy false deep
  /-- Both exact release paths are present in their actual order. -/
  via : ∃ first,
    InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778) key.length 3 first ∧
    InputRelease first array ptr (coreAMD64EvalScriptBase + 13830) signature.length 14 t
  /-- The original physical allocation has zero occupied slots. -/
  head : Core.Output.Header t.mem (sp + 1984#64) array array (array + 96#64)
  /-- Both caller frames are live. -/
  caller : Caller t.mem
  /-- The interpreter frame and all external reads remain intact. -/
  reads : ComparedReads done.mem t.mem

/-- The checked helper success with a false result reaches the
second release return with the active array empty. -/
theorem CheckerExit.consume
    (h : CheckerExit hash signature key ptr address array v u done copy false deep)
    (size : hash.length = 20) :
    ∃ t, ConsumedInputs hash signature key ptr address array v u done t copy deep := by
  obtain ⟨first, one⟩ := h.popKey size
  obtain ⟨t, two⟩ := h.popSignature size one
  exact ⟨t, h, ⟨first, one, two⟩, two.header (one.header h.stack.header),
    two.caller (one.caller h.caller),
    fun a k safe => (two.reads.1 a k safe).trans (one.reads.1 _ _ safe),
    fun off k fit => (two.reads.2 off k fit).trans (one.reads.2 _ _ fit)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
