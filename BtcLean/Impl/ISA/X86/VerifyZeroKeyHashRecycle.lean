import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashPopped
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRecycle

/-!
  # Allocating the digest after dropping the empty copy

  The empty key remains installed while Core drops the empty copy.

  Checked claims:
  * The payload index reserved during OP_DUP supplies the digest
    allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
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

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

/-- The null pop leads to a checked allocation of 20 bytes at the reserved
payload address without touching the live items. -/
theorem ZeroKeyRemoved.allocate
    (h : ZeroKeyRemoved hash signature array fresh call result returned) :
    ∃ request alloc, Recycled signature [] (signatureSlot signature) 0 array fresh returned request
        alloc := by
  obtain ⟨r, _, arg, _, frame, _, _, _, stack, _⟩ := h.control
  obtain ⟨top, bp, _, slotAt, tls, clear⟩ := h.release.saved
  have code := region_mapped h.release.image 2903 66
  have exec := region_span frame.exec (by decide +kernel : 2903 + 66 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.requestCode_eq] at code exec
  have digest := h.digest.1
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  have run := Eval.Hash.reserveNull (r := returned.regs) (f := returned.flags)
    (fs := returned.fsBase) code exec top bp slotAt (stack.trans arg) h.stack.header digest
    frame.access (readable (by decide)) (h.stack.storage.2.2.2.1.field 48 24 (by decide))
    (writable (by decide) (by decide)) (by decide)
  rw [← show returned.pc = coreAMD64EvalScriptBase + 2903#64 + 0 from h.release.pc] at run
  obtain ⟨_, s, path, target, seg, rsp, rbp, r12, slot, len, size, df, state⟩ := run
  have pc : s.pc = coreAMD64OperatorNewBase := target
  have direction : s.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  have ret : readLE s.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 2969 := by
    rw [state]
    exact Scan.read_eight ..
  have reply := replacementAt pc rsp ret len
  have saved := VerifyWitness.resume_abi (survivors signature [] (signatureSlot signature) 0 array)
      s
    (Core.SequencePool.payload 2)
  have ex : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size :=
    executable (by decide) (by decide +kernel)
  have pool := h.release.supply.path path
  have next := Eval.preserve path h.release.image frame.exec
  refine ⟨s, VerifyWitness.resume s (Core.SequencePool.payload 2), path, pc, ?_,
    libraryEntry rsp direction ret (by decide), len, ⟨reply, h.release.dup.symm⟩, saved, ?_,
    by rw [saved.1, rsp, ret],
    ⟨by rw [saved.2.1, rsp]; rfl, (saved.2.2.2.1 5 (by decide)).trans rbp,
      (saved.2.2.2.1 12 (by decide)).trans r12, (saved.2.2.2.1 3 (by decide)).trans slot,
      (saved.2.2.2.1 13 (by decide)).trans size, saved.2.2.1.trans (seg.trans tls),
      (VerifyWitness.resume_direction ..).1⟩, state, next, pool⟩
  · rw [pc]
    exact ⟨Eval.preserve path h.release.alloc ex, ex⟩
  rw [h.release.slots, h.release.dup]
  have room := (h.release.earlier.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
  exact room.payloadFresh access (by simp) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
