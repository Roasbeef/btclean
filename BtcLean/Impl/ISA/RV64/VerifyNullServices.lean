import BtcLean.Impl.ISA.RV64.VerifyInitialEnterDup
import BtcLean.Impl.ISA.RV64.VerifyBackupGrow
import BtcLean.Impl.ISA.RV64.EvalInitialDupStep
import BtcLean.Impl.ISA.Core.StackItemsBackedFrame

/-!
  # Growth services for the locking stack with a null signature

  Checked claims:
  * All occupied slots and the next allocation avoid the saved stack.
  * The actual key length determines the temporary and payload requests.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {r : Nat → Word} {m : Memory} {s t : State} {xs : List UInt8}
open VerifySequenceFixture (live)
open SequencePool (headers Earlier)
open StackItems (Items)
variable {ptr : Word} {items : Items}
open VerifySequencePool (access)
variable {count : Nat}

/-- All occupied slots and their original allocations survive the
extension of the live set at the first locking handler. -/
theorem protectedIncoming (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000)
    (h : Eval.Payload.Sequence.Incoming permissions live m r items (headers count) count) :
    Eval.Payload.Sequence.Incoming permissions lockLive m r items (headers count) count := by
  obtain ⟨pos, fits, header, ⟨entries, owned, slots⟩, position, marker⟩ := h
  refine ⟨pos, fits, header, ⟨entries, owned.extended (backupFresh early small), ?_⟩,
    position.mono moreLive, marker.mono moreLive⟩
  rw [lockLive, StackItems.withItems_region]
  exact StackItems.extendFresh slots (backupHeaders bound)

/-- The measured OP_DUP calls can all be served with the whole
saved array and all saved payloads protected. -/
theorem vectorServices {dst top : Word}
    (early : Earlier live items) (size : items.length = 2)
    (pos : 0 < xs.length) (bound : xs.length ≤ 520) :
    Eval.Dup.VectorServices permissions lockLive respond coreRV64EvalScriptBase 0x5300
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
