import BtcLean.Impl.ISA.RV64.VerifyBackupRegion

/-!
  # RV64 stack growth with an outstanding saved stack

  The allocator's temporary, array and payload addresses do not
  depend on the P2SH bit. Their separation from the saved vector
  must still be checked at the reached requests.

  Checked claims:
  * The doubled array lies outside the entire backup reservation.
  * All OP_DUP allocation and release services protect the backup.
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

open StackCopy (beforeMove)

/-- Array growth reserves both old stacks, the original payloads
and the temporary reader while allocating the larger array. -/
theorem backupGrowth (early : Earlier live items) (small : items.length ≤ 1000)
    (legal : cap ≤ 520) :
    Heap.Fresh (beforeMove (retain lockLive items (reader cap) cap)
        (headers items.length) items.length) permissions.readable permissions.writable
      0 0 (headers (2 * items.length)) (48 * items.length) := by
  have base := (early.growth access small legal legal).1
  have apart := backupHeaders (count := 2 * items.length) (by omega)
  rw [show 24 * (2 * items.length) = 48 * items.length by omega] at apart
  refine StackItems.restrictFresh (StackItems.extendFresh base apart) ?_
  rintro x ((((old | added) | data) | payload) | header)
  · exact .inl (.inl (.inl (.inl old)))
  · exact .inr added
  · exact .inl (.inl (.inl (.inr data)))
  · exact .inl (.inl (.inr payload))
  · exact .inl (.inr header)

/-- The measured OP_DUP calls can all be served with the whole
saved array and both saved payloads protected. -/
theorem backupServices {dst top : Word}
    (early : Earlier live items) (size : items.length = 2)
    (pos : 0 < xs.length) (bound : xs.length ≤ 520) :
    Eval.Dup.Services permissions lockLive respond coreRV64EvalScriptBase 0x5300
      top dst (headers 2) ptr items xs s := by
  rw [← size]
  refine ⟨?_, fun _ => VerifySequencePool.moves _, ?_⟩
  · intro call _ pc _ _ _ _ ra arg
    exact ⟨_, VerifySequencePool.dupReply pc ra arg bound, VerifyPairExample.allocated ..,
      SequencePool.reader_fresh access (belowReader early (by omega) (by omega :
        items.length ≤ 2000)) (by decide : 0 ≤ 520) pos (by omega)⟩
  intro dest t path
  obtain ⟨_, _, alloc, _⟩ := path
  obtain rfl := VerifySequencePool.dupAddress alloc bound
  obtain ⟨header, data, release⟩ := VerifySequencePool.growReserved
    (by omega : items.length ≤ 1000) (retainBackup early bound)
    (backupGrowth early (by omega) bound) bound top t
  exact ⟨⟨header, data, fun _ _ _ => VerifySequencePool.moves _, release⟩,
    fun _ _ _ _ _ => VerifySequencePool.dupReleases _ _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
