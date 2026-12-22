import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupReady

/-!
  # The x86-64 one-byte saved payload

  The one-byte case passes through MOVZX and a byte store.
  Both copy routes supply the same verified inputs to +1400.

  Checked claims:
  * In the one-byte branch the original byte is read by the linked code.
  * Only the byte at the destination pointer changes.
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

/-- Only the bulk path enters the library. Each path starts at the
reached length comparison and stops before advancing either cursor. -/
def Via (second : Bool) (ptr : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace permissions s t
  else ∃ back, Memmove.Via permissions (occupied (buffer second)) answer move
    (coreAMD64VerifyScriptBase + 1397) (sp + 1864) ptr (buffer second) n s back ∧
    CheckedTrace permissions back t

/-- Both routes arrive with the exact bytes and the original length. -/
structure Copied (second : Bool) (ptr : Word) (n : Nat) (s t : State) : Prop where
  /-- The trace includes the reached library response if one was needed. -/
  path : Via second ptr n s t
  /-- The shared increment is next. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 1400
  /-- The verifier's caller and status pointer are restored. -/
  caller : t.fsBase = 0x6000 ∧ Live sp (registers 9) t.regs
  /-- The vector cursors have yet to advance. -/
  slots : t.regs 3 = source second ∧ t.regs 13 = cursor second ∧ t.regs 14 = vector
  /-- The next addition uses the new allocation and measured length. -/
  args : t.regs 1 = buffer second ∧ t.regs 12 = word n
  /-- The call may overwrite its own link. -/
  kept : Heap.Preserved (occupied (buffer second)) (sp + 1864#64) 8 s.mem t.mem
  /-- Every byte in the copy came from the input. -/
  bytes : ∀ i, i < n → t.mem (buffer second + word i) = s.mem (ptr + word i)

/-- A length of one leads to the checked byte store and the
correct allocation pointer at the common increment. -/
theorem Ready.inlineCopy (h : Ready second ptr 1 s)
    (code : Mapped coreAMD64VerifyScriptBase verdictCode s.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size)
    (read : UserSpan permissions.readable ptr 1) (span : Span (occupied vector) ptr 1) :
    ∃ t, Copied second ptr 1 s t := by
  have fresh := bufferFresh second (by decide : 1 ≤ 520)
  have phase := backupByte (r := s.regs) (fs := s.fsBase) code
    (by rw [h.args.2.1]; exact read) (by rw [h.args.1]; exact fresh.2.1) ex
  have pc : s.pc = coreAMD64VerifyScriptBase + 1673 := h.pc
  have flags : s.flags = .compare true 1 1 := h.flags
  rw [← pc, ← flags] at phase
  obtain ⟨_, t, trace, loc, tls, mem, rsp, bp, err, src, dest, vec, buf, len⟩ := phase
  rw [h.args.1, h.args.2.1] at mem
  have copy : Copy.Prefix s.mem t.mem ptr (buffer second) 1 1 := by
    rw [mem]
    simpa only [word, BitVec.add_zero] using
      (Copy.start (m := s.mem)).advance (fresh.apart (earlier second span)) (by decide) (by decide)
  obtain ⟨thread, top, frame, status⟩ := h.caller
  exact ⟨t, by rw [Via, ite_eq_left rfl]; exact trace, loc, ⟨tls.trans thread, rsp.trans top,
    bp.trans frame, err.trans status⟩, ⟨src.trans h.slots.1, dest.trans h.slots.2.1,
    vec.trans h.slots.2.2⟩, ⟨buf.trans h.args.1, len.trans h.args.2.2⟩,
    fun _ _ liveAt _ => copy.1 _ _ (fresh.apart liveAt), copy.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
