import BtcLean.Impl.ISA.RV64.VerifyBackupComplete
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPlacedStore

/-!
  # RV64 commitment allocation beside the saved stack

  Keep the original responder and its next payload index. The
  separate stack copy stays live during both the reader allocation
  and the subsequent insertion in a spare vector slot.

  Checked claims:
  * The reader may allocate with both stacks protected.
  * The fourth payload uses the measured index and a separate slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)
open Eval.Payload.Sequence (during InsertHeap)
open Eval.Payload (withBuffer)
open KeyHash (Reservation Supply LiteralRead Placed)
open VerifySequencePool (index)

omit supplied in
/-- With three items and capacity four, insertion uses the spare
slot, leaves the headers in place and protects the saved copy. -/
theorem insertFourth (early : Earlier live items) (three : items.length = 3)
    (mark : index s.mem = 3) :
    InsertHeap permissions (retain lockLive items (reader 20) 20) respond
      coreRV64EvalScriptBase 0x5300 (headers 4) (reader 20) 3 4 20 s := by
  have keep := (retainBackup early (by decide : 20 ≤ 520)).array (by decide : 4 ≤ 2000)
  rw [three] at keep
  rw [InsertHeap, ite_eq_right (by decide)]
  refine ⟨?_, fun _ => VerifySequencePool.moves _⟩
  intro call trace pc _ _ _ _ ra _
  have held : Reserved 3
      (withBuffer (during (retain lockLive items (reader 20) 20) (s.regs 2))
        (headers 4) (24 * 4)) := fun a h => keep a (h.imp_left And.left)
  exact ⟨_, VerifySequencePool.dataReply pc (.inr ra)
    ((VerifySequencePool.unchanged trace).trans mark),
    VerifySequencePool.given_abi held (by decide) ..,
    keep.payloadFresh access (by decide) (by decide)⟩

/-- At the returned reader call, the measured allocator can
supply both buffers and the stack supports the saved region. -/
theorem HashEntry.supply (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w) :
    Reservation lockLive ptr address array signature.data key.data ∧
      Supply ptr address array signature.data key.data w lockLive := by
  obtain ⟨y, stack, next⟩ := pub.path
  have hist := h.history size done
  have early := hist.earlier (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2
  have pos := stack.indexFrom hist
  have tag : index w.mem = 3 := by rw [next.2.2.1]; exact pos
  obtain ⟨_, copy, _⟩ := stack.1
  obtain ⟨rfl, _, _⟩ := copy.kept
  refine ⟨⟨moreLive, fun prev => protectedEntries early (by simp) (by decide) prev⟩,
    rfl, tag, ?_, ?_⟩
  · exact VerifySequencePool.allocator (cap := 0)
      (belowReader early (by simp) (by decide : 4 ≤ 2000)) (by decide) _ _
  intro buf read path
  obtain ⟨eq, same⟩ := VerifySequencePool.readerAddress (n := 20) path (by decide)
  subst buf
  exact ⟨rfl, same.trans tag, insertFourth early rfl (same.trans tag)⟩
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
