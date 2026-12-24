import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashKeeps
import BtcLean.Impl.ISA.X86.VerifyUnlockHashPrepared

/-!
  # OP_HASH160 publication with an empty key, prepared

  The second occupied slot holds a null vector throughout this
  operation.

  Checked claims:
  * The copy preserves the caller and the unpublished digest slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

/-- The original program and its state remain ready to complete
HASH160 and continue at the 20-byte push opcode. -/
structure ZeroKeyPrepared (hash signature : List UInt8) (array : Word)
    (call copied : State) : Prop where
  /-- Only the signature and key are occupied so far. -/
  stack : ItemStack permissions live copied.mem sp array 4 (zeroKeyItems signature)
  /-- The live source vector retains its actual original capacity. -/
  cap : readLE copied.mem (sp + 976#64) 8 = reader 20 + 20
  /-- The 23 unread bytes still match the selected locking script. -/
  rest : Core.ScriptRange copied.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The frame, cursor, opcode position and two charges survive. -/
  control : ∃ r, copied.regs 12 = r 6 ∧
    Control r (readLE call.mem (sp + 108#64) 4) copied.mem
  /-- The release target remains mapped and executable. -/
  target : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete copied.mem ∧
    UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size

/-- The copy frame protects all fields needed to publish the new
slot and call sized delete again on the separate temporary. -/
theorem preparedZeroKey
    (h : Transferred signature [] (signatureSlot signature) 0 array fresh stub copied)
    (base : ZeroKeyRemoved hash signature array fresh call result returned)
    (reserve : Recycled signature [] (signatureSlot signature) 0 array fresh returned request alloc)
    (transfer : AtTransfer array fresh alloc stub) (size : hash.length = 20) :
    ZeroKeyPrepared hash signature array call copied := by
  have kept := h.kept reserve transfer
  have slots := base.release.slots
  obtain ⟨r, script, ctrl⟩ := base.control
  have low : DisjointRead (sp - 8) 8 sp 1848 := separate (by decide) (by decide) (by decide)
  refine ⟨duringZeroKeyStack kept slots base.stack, ?_, base.rest.after ?_, ⟨r, ?_,
    ctrl.after (kept.retained slots) h.code⟩, ?_⟩
  · rw [kept.low slots (held (by decide)) (low.field 976 8 (by decide))]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using base.digest.1.2.2
  · intro i hi
    have bound : i < 23 := by simpa [size] using hi
    have area : DisjointRead (sp - 8) 8 (data + 2) 23 :=
      separate (by decide) (by decide) (by decide)
    have eq := kept.low slots ((held (by decide)).field i 1 bound) (area.field i 1 bound)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · rw [h.abi.2.2.2.1 12 (by decide), transfer.saved.2.1, reserve.saved.2.2.1, script]
  have image := base.release.free
  have ex : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have moved := Eval.preserve reserve.path image ex
  have onReturn : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete alloc.mem :=
    reserve.abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel))) moved
  exact ⟨h.abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel)))
    (Eval.preserve transfer.path onReturn ex), ex⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
