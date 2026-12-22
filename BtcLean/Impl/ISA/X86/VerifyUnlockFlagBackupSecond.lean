import BtcLean.Impl.ISA.X86.VerifyBackupAgain
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSource

/-!
  # The second payload allocation in the P2SH loop

  After the first iteration the advanced cursors identify the
  key slot and its new header. The linked comparison has reached
  +1428, so the second request reads directly from that slot.

  Checked claims:
  * The key length controls the request and the second cursor selects the reply.
  * The allocator at the same linked address sees the new cleared header.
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

open BtcLean.Impl.ISA.TokenizerImages

variable {key : List UInt8} {address : Word}

/-- The next checked iteration clears the second slot and
passes the exact key length to the linked allocator. -/
theorem secondCall {signature : List UInt8} (h : Advanced false signature b)
    (pos : 0 < key.length) (small : key.length ≤ 520)
    (item : Output.Holds b.mem (source true) address (address + word key.length) key)
    (code : Mapped coreAMD64VerifyScriptBase verdictCode b.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size)
    (new : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew b.mem)
    (exec : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size) :
    ∃ c, Pending true key.length b c := by
  have pc : b.pc = coreAMD64VerifyScriptBase + 1428 := h.pc
  have old : b.regs 3 = source true := h.slots.1
  have dst : b.regs 13 = cursor true := h.slots.2.1
  obtain ⟨tls, rsp, rbp, err⟩ := h.caller
  have phase := backupAgain (f := b.flags) (fs := b.fsBase) (buf := address)
    code (readable (by decide)) (writable (by decide) (by decide)) rsp rbp
    (by rw [old]; exact sourceRead true) (by rw [dst]; exact cursorWrite true)
    pos small (by rw [old]; exact item.1.1) (by rw [old]; exact item.1.2.1) (by decide) ex
  rw [← pc] at phase
  obtain ⟨_, c, path, target, thread, stack, frame, status, src, dest, base, len, size,
    link, read, mem⟩ := phase
  have trace : CheckedTrace permissions b c := path
  have entry : c.pc = coreAMD64OperatorNewBase := target
  rw [dst] at mem
  refine ⟨c, trace, ⟨target, ?_, ?_, stack, by rw [stack]; decide, read, link, size⟩,
    ⟨thread.trans tls, frame, status.trans err⟩, ⟨src.trans old, dest.trans dst, base.trans
    h.slots.2.2⟩, len, ?_, mem⟩
  · rw [entry]
    exact Eval.preserve trace new exec
  · rw [entry]
    exact exec
  rw [mem]
  exact copyCleared (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
