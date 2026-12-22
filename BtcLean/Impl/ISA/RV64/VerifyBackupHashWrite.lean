import BtcLean.Impl.ISA.RV64.VerifyBackupDigestInputs
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWrite

/-!
  # The RV64 hash path from the selected handler

  A path witness records equality with the actual reached state.
  Both P2SH branches then share the same allocator, fill, constructor
  and SHA-256 call proofs. The constructor path cannot choose a
  different copy of the key.

  Checked claims:
  * The measured method receives exactly the copied public key.
  * Its starting state is the state returned by the second opcode dispatch.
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

/-- The linked caller enters SHA-256 Write on the duplicate, with
the actual handler state retained in the allocation witness. -/
theorem HashEntry.write (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ x, KeyHash.Writing sig hash signature.data key.data ptr address array fresh x (Eq t) := by
  have start := h.inputs size
  have space := h.space seq
  have ready : Heap.Fresh (protect live
      [(ptr, signature.data), (address, key.data), (fresh, key.data)] array 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 :=
    StackItems.restrictFresh space (fun _ held =>
      held.elim (fun older => .inl (StackItems.mono moreLive older)) .inr)
  obtain ⟨call, out, buffer⟩ := start.acquire (sig := sig) (start := Eq t) rfl ready
  obtain ⟨back, u, reached⟩ := buffer.beginSha start size
  obtain ⟨v, ctor⟩ := reached.callSha start size
  exact ctor.write

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
