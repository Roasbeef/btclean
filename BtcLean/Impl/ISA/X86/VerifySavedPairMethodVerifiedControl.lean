import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedResources
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodControl

/-!
  # After verification the locking interpreter can finish

  Use the original comparison handler and the reads retained by the
  nested verifier rather than rebuilding a second invocation.

  Checked claims:
  * Preserving the interpreter reads suffices for the final depth check.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

/-- The loop fields needed for successful interpreter exit remain
available after both releases and publication of either item. -/
theorem VerifiedExit.readerState
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok)
    (equal : EqualAt hash (Core.SequencePool.headers 4) items loop earlier target)
    (after : ComparedReads done.mem heap) :
    FalseControl heap := by
  obtain ⟨_, _, ip, _, pass, bound, keep, _⟩ := h.preserved
  obtain ⟨_, _, _, handler⟩ := bound.start.via
  obtain ⟨one, depth⟩ := bound.start.exitFields pass equal
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (a : ScratchGap true (sp + off) k)
      (b : DisjointRead signatureBuffer 784 (sp + off) k)
      (c : DisjointRead (sp + 56) 8 (sp + off) k)
      (d : DisjointRead (sp + 178) 1 (sp + off) k) :
      readLE heap (sp + off) k = readLE ip.mem (sp + off) k :=
    (after.2 _ _ fit).trans (keep.read _ _ (by
      simpa [word] using (held (a := sp) (n := 1856) (by decide)).field off.toNat k fit) a b c d)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals simp (disch := first | decide |
      exact separate (by decide) (by decide) (by decide))
      only [Eval.References, same]
    exacts [bound.start.fields.refs, bound.start.fields.last, bound.start.fields.active,
      bound.start.fields.version, bound.start.fields.main, bound.start.fields.status,
      bound.start.fields.alt]
  all_goals simp (disch := first | decide |
      exact separate (by decide) (by decide) (by decide))
    only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  exacts [one, depth, handler.count, handler.iter, handler.empty]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
