import BtcLean.Impl.ISA.X86.VerifyStackReady
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBulk

/-!
  # Copying the bytes of one item of the x86-64 stack

  A single byte is moved inline. A longer payload goes through the resolved
  memmove. Both paths meet at the same address.

  Checked claims:
  * Every byte in the reserved payload matches the corresponding source byte.
  * The cursors, the earlier items and the caller survive on both paths.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {i n : Nat} {src buf : Word} {s t : State} {xs : List UInt8}

/-- Only the bulk path enters the library. Each path starts at the length
comparison and stops before advancing either cursor. -/
def ViaTransfer (i : Nat) (buf : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace permissions s t
  else ∃ back, Memmove.Via permissions (occupied (area i)) stackReply move
    (coreAMD64VerifyScriptBase + 1397) (sp + 1864) buf (area i) n s back ∧
    CheckedTrace permissions back t

/-- Both routes arrive with the exact bytes and the original length. -/
structure Copied (i : Nat) (src buf : Word) (n : Nat) (s t : State) : Prop where
  /-- The trace includes the library response if one was needed. -/
  path : ViaTransfer i buf n s t
  /-- The shared increment is next. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 1400
  /-- The verifier's caller and status pointer are restored. -/
  caller : t.fsBase = 0x6000 ∧ Live sp (registers 9) t.regs
  /-- The vector cursors have yet to advance. -/
  slots : t.regs 3 = src ∧ t.regs 13 = cell i ∧ t.regs 14 = backup
  /-- The next addition uses the new storage and the measured length. -/
  args : t.regs 1 = area i ∧ t.regs 12 = word n
  /-- The call may overwrite its own link. -/
  kept : Heap.Preserved (occupied (area i)) (sp + 1864#64) 8 s.mem t.mem
  /-- Every byte in the copy came from the input. -/
  bytes : ∀ j, j < n → t.mem (area i + word j) = s.mem (buf + word j)

/-- A length of one leads to the checked byte store. -/
theorem Ready.inlineCopy (h : Ready i src buf 1 s) (code : CopyCode s.mem) (legal : i < 1000)
    (at' : InPool buf 1) : ∃ t, Copied i src buf 1 s t := by
  have fresh := areaFresh legal (by decide : 1 ≤ 520)
  have phase := backupByte (r := s.regs) (fs := s.fsBase) code.text
    (by rw [h.args.2.1]; exact readable (at'.2.trans (by decide)))
    (by rw [h.args.1]; exact fresh.2.1) codeEx
  have pc : s.pc = coreAMD64VerifyScriptBase + 1673 := h.pc
  have flags : s.flags = .compare true 1 1 := h.flags
  rw [← pc, ← flags] at phase
  obtain ⟨_, t, trace, loc, tls, mem, rsp, bp, err, old, dest, vec, ptr, len⟩ := phase
  rw [h.args.1, h.args.2.1] at mem
  have copy : Copy.Prefix s.mem t.mem buf (area i) 1 1 := by
    rw [mem]
    simpa only [word, BitVec.add_zero] using
      (Copy.start (m := s.mem)).advance (fresh.apart (at'.span legal)) (by decide) (by decide)
  obtain ⟨thread, top, frame, status⟩ := h.caller
  exact ⟨t, by rw [ViaTransfer, ite_eq_left rfl]; exact trace, loc, ⟨tls.trans thread,
    rsp.trans top, bp.trans frame, err.trans status⟩, ⟨old.trans h.slots.1,
    dest.trans h.slots.2.1, vec.trans h.slots.2.2⟩, ⟨ptr.trans h.args.1, len.trans h.args.2.2⟩,
    fun _ _ liveAt _ => copy.1 _ _ (fresh.apart liveAt), copy.2⟩

/-- For a bulk transfer the resolved library supplies the destination's
contents and returns to the shared increment. -/
theorem Ready.bulkCopy (h : Ready i src buf n s) (code : CopyCode s.mem) (legal : i < 1000)
    (at' : InPool buf n) (bulk : 1 < n) (small : n ≤ 520) : ∃ t, Copied i src buf n s t := by
  have fresh := areaFresh legal small
  have span := at'.span legal
  have gap := linkApart at'.1 (at'.2.trans (by decide))
  have phase := backupMove (r := s.regs) (f := s.flags) (fs := s.fsBase) code.text codeEx
    h.caller.2.1 (writable (by decide) (by decide))
  have pc := h.pc
  rw [ite_eq_right (by omega)] at pc
  rw [← pc] at phase
  obtain ⟨_, a, trace, loc, tls, mem, rsp, bp, err, srcReg, dest, vec, len, dst, arg, size⟩ :=
    phase
  have path : CheckedTrace permissions s a := trace
  have writes : Scan.Framed s.mem a.mem (sp + 1864#64) 8 := by
    rw [mem]
    exact fun _ _ away => away.read_store _ _
  have library : Memmove.Resolved permissions 0 move a.mem := by
    obtain ⟨stub, ex, read, jump, ok⟩ := code.library
    exact ⟨Eval.preserve path stub ex, ex, read,
      (writes _ _ (separate (by decide) (by decide) (by decide))).trans jump, ok⟩
  have link : readLE a.mem (a.regs 4) 8 = coreAMD64VerifyScriptBase + 1397 := by
    rw [rsp, mem]
    exact Scan.read_eight ..
  rw [h.args.1] at dst
  rw [h.args.2.1] at arg
  rw [h.args.2.2] at size
  obtain ⟨b, via, moved⟩ := Memmove.invoke (r := a.regs) (f := a.flags) (fs := a.fsBase)
    library (transfer (occupied (area i))) (by rw [rsp]; decide)
    (by rw [rsp]; exact readable (by decide))
    (by rw [rsp]; exact initial (held (by decide)) legal)
    (by rw [link]; decide) size bulk small
    (by rw [arg]; exact readable (at'.2.trans (by decide)))
    (by rw [arg]; exact span)
    (by rw [dst]; exact fresh.2.1) (by rw [dst]; exact fresh.1.2.2)
  have entry : (⟨0 + coreAMD64MemmovePLTBase, a.regs, a.flags, a.mem, a.fsBase⟩ : State) = a := by
    rw [VectorFrame.zeroAdd, ← loc]
  rw [entry] at moved via
  rw [link, rsp, arg, dst] at via
  obtain ⟨⟨ret, stack, segment, saved, keep⟩, value, copied⟩ := moved
  rw [link] at ret
  rw [rsp] at stack
  rw [dst] at value
  rw [arg, dst] at copied
  have text := keep.mapped (initial (held (by decide +kernel)) legal)
    (Eval.preserve path code.text codeEx)
  have resume := backupResume (r := b.regs) (f := b.flags) (fs := b.fsBase) text codeEx
  rw [← ret] at resume
  obtain ⟨_, t, back, done, fs, same, top, frame, status, old, target, base, ptrReg, count⟩ :=
    resume
  obtain ⟨thread, _, cbp, cerr⟩ := h.caller
  refine ⟨t, ?_, done, ⟨fs.trans (segment.trans (tls.trans thread)), top.trans stack,
    frame.trans ((saved 5 (by decide)).trans (bp.trans cbp)),
    status.trans ((saved 15 (by decide)).trans (err.trans cerr))⟩,
    ⟨old.trans ((saved 3 (by decide)).trans (srcReg.trans h.slots.1)),
    target.trans ((saved 13 (by decide)).trans (dest.trans h.slots.2.1)),
    base.trans ((saved 14 (by decide)).trans (vec.trans h.slots.2.2))⟩,
    ⟨ptrReg.trans value, count.trans ((saved 12 (by decide)).trans (len.trans h.args.2.2))⟩,
    ?_, ?_⟩
  · rw [ViaTransfer, ite_eq_right (by omega)]
    exact ⟨b, via.prepend path, back⟩
  · intro x k active away
    rw [same, keep.read active, mem, away.read_store]
  intro j hj
  rw [same, copied j hj, writes.byte gap hj]

/-- Every nonempty length reaches the shared increment. -/
theorem Ready.copy (h : Ready i src buf n s) (code : CopyCode s.mem) (legal : i < 1000)
    (at' : InPool buf n) (pos : 0 < n) (small : n ≤ 520) : ∃ t, Copied i src buf n s t := by
  by_cases single : n = 1
  · subst single
    exact h.inlineCopy code legal at'
  exact h.bulkCopy code legal at' (by omega) small

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
