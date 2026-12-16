import BtcLean.Impl.ISA.X86.VerifyUnlockTrueFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerControl

/-!
  # The shared x86-64 CHECKSIG exit fields

  The original cursor, alternate stack and control depth do not
  depend on the item value. FalseControl records these fields only.

  Checked claims:
  * The same control state follows either checker result under protected reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

open Core.SequencePool (signatureBuffer)
variable {fresh : Word} {call result : State}

/-- The version, depth, ordinal and reader at the CHECKSIG dispatch
survive the helper and any continuation that preserves these reads. -/
theorem CheckerExit.readerState
    (h : CheckerExit hash signature key ptr address array v u done copy ok deep)
    (equal : AtEqualVerify hash signature key ptr address array fresh call result v)
    (after : ComparedReads done.mem heap) :
    FalseControl heap := by
  obtain ⟨origin, _, bound, keep, _⟩ := h.preserved
  obtain ⟨_, _, _, _, _, handler⟩ := bound.start.via
  obtain ⟨one, depth⟩ := bound.start.exitFields equal
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (a : ScratchGap deep (sp + off) k)
      (b : DisjointRead signatureBuffer 784 (sp + off) k)
      (c : DisjointRead (sp + 56) 8 (sp + off) k)
      (d : DisjointRead (sp + 178) 1 (sp + off) k) :
      readLE heap (sp + off) k = readLE origin.mem (sp + off) k :=
    (after.2 _ _ fit).trans (keep.read _ _ (by
      simpa [word] using (held (a := sp) (n := 1856) (by decide)).field off.toNat k fit) a b c d)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals simp (disch := first | decide |
      cases deep <;> exact separate (by decide) (by decide) (by decide))
      only [Eval.References, same]
    exacts [bound.start.fields.refs, bound.start.fields.last, bound.start.fields.active,
      bound.start.fields.version, bound.start.fields.main, bound.start.fields.status,
      bound.start.fields.alt]
  all_goals simp (disch := first | decide |
      cases deep <;> exact separate (by decide) (by decide) (by decide))
    only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  exacts [one, depth, handler.count, handler.iter, handler.empty]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
