import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseEval
import BtcLean.Impl.ISA.RV64.VerifyNullItem

/-!
  # The checked false header at the public verifier

  The interpreter clears a separate status word before it returns.
  The stack still owns the same allocation even though both operand
  buffers have been released.

  Checked claims:
  * The verifier sees one null item in the original four-slot array.
  * The allocation remains disjoint from the verifier's live memory.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The returned stack has one null item and the original four-slot
array, disjoint from the verifier's live memory. -/
theorem FalseOutput.headersAt (h : FalseOutput hash signature key ptr address array v out) :
    Core.Output.Header out.mem (sp + 56) array (array + 24) (array + 96) ∧
    Core.Output.Header out.mem array 0 0 0 ∧
    Core.Heap.Fresh live permissions.readable permissions.writable 0 0 array 96 := by
  obtain ⟨rfl, z, depth, _, _, _, _, _, _, mem⟩ := h
  obtain ⟨_, result, _, _, _, stack, _⟩ := depth
  obtain ⟨head, slot⟩ := falseStack_header result.active.store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers 4) 24 := away (by decide)
  rw [mem, stack]
  exact ⟨head.after fun i hi => (frame.field i 8 hi).read_store ..,
    slot.after fun i hi => (buffer.field i 8 hi).read_store ..,
    Eval.Payload.freshPrior result.active.store.contents.2.2 fun _ old => .inl old⟩

/-- After a bad key shape, the caller has one null item in the
original four-slot allocation. -/
theorem FalseEval.headersAt (h : FalseEval hash signature key ptr address array s out) :
    Core.Output.Header out.mem (sp + 56) array (array + 24) (array + 96) ∧
    Core.Output.Header out.mem array 0 0 0 ∧
    Core.Heap.Fresh live permissions.readable permissions.writable 0 0 array 96 := by
  obtain ⟨_, result⟩ := h.output
  exact result.headersAt

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
