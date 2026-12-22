import BtcLean.Impl.ISA.X86.VerifyNullHashPopped

/-!
  # Returning from the third slot's sized delete

  The flag-bearing caller still has a three-element stack. The
  linked pop uses the occupied end, reads the selected key slot
  and passes its original pointer and length to sized delete.

  Checked claims:
  * The copied key is deleted with its exact allocation size.
  * The signature and original key remain live below the new occupied end.
  * The local HASH160 vector and common locking controls survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {call result : State}

/-- The delete arguments select the third payload and no part of
the two earlier slots, their array or the digest buffer. -/
theorem NullDigested.drop (h : NullDigested flags hash key s call result)
    (bound : key.length ≤ 520) :
    ∃ returned, Dropped [] key 0 keySlot (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) result returned := by
  obtain ⟨pop, edge⟩ := h.value.pop h.control rfl rfl
  have images := h.images.path edge.path
  have reply := deleteAt edge.pc
  have abi := VerifyWitness.resume_abi
    (survivors [] key 0 keySlot (Core.SequencePool.headers 4)) pop 0
  refine ⟨VerifyWitness.resume pop 0, h.earlier, rfl, rfl, ?_,
    ⟨pop, edge, images.free, executable (by decide) (by decide +kernel), reply, abi, rfl⟩,
    edge.entry.2.2.2.2.1, ⟨?_, (abi.2.2.2.1 5 (by decide)).trans edge.regs.1,
      (abi.2.2.2.1 12 (by decide)).trans edge.regs.2.1,
      (abi.2.2.2.1 14 (by decide)).trans edge.main,
      abi.2.2.1.trans edge.regs.2.2, (VerifyWitness.resume_direction ..).1⟩,
    images.code, images.alloc, (h.value.supply.path edge.path).delete edge.pc reply⟩
  · have room := (h.earlier.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
    exact room.payloadFresh access (by simp) bound
  rw [abi.2.1, edge.entry.1]
  rfl

/-- The caller after sized delete retains the computed hash
and both original active items for the existing publication code. -/
theorem NullDigested.removed (h : NullDigested flags hash key s call result)
    (size : hash.length = 20) (bound : key.length ≤ 520) :
    ∃ returned, NullRemoved hash key (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result returned := by
  obtain ⟨returned, del⟩ := h.drop bound
  obtain ⟨digest, rest⟩ := droppedNullRemaining del h.value size
  exact ⟨returned, del, droppedNullStack del h.value.stack, digest, rest, s.regs,
    del.saved.2.2.1.trans h.script, h.control.after del.retained del.image⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
