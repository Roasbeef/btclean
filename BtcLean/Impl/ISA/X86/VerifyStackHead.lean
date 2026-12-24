import BtcLean.Impl.ISA.X86.VerifyStackPending
import BtcLean.Impl.ISA.X86.VerifyStackCode
import BtcLean.Impl.ISA.X86.VerifyBackupAgain
import BtcLean.Impl.ISA.X86.VerifyBackupAgainNull
import BtcLean.Impl.ISA.X86.VerifyCopyPayload
import BtcLean.Impl.ISA.X86.VerifyCopyNull

/-!
  # Entering an iteration of the x86-64 copy loop

  The first iteration starts right after the array allocation, with the
  destination in the return register. The later ones start at another
  address, with the destination in a callee-saved register.

  Checked claims:
  * Both entries request the measured length of a nonempty item.
  * Both entries skip the allocation for an empty item.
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

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

variable {i : Nat} {src stop buf : Word} {xs : List UInt8} {b : State}

/-- The state at the start of one iteration. -/
structure Head (i : Nat) (src stop : Word) (b : State) : Prop where
  /-- The first iteration has its own entry. -/
  pc : b.pc = coreAMD64VerifyScriptBase + if i = 0 then 1302 else 1428
  /-- The thread, the stack and the status pointer are the verifier's. -/
  caller : b.fsBase = 0x6000 ∧ Live sp (registers 9) b.regs
  /-- The source cursor names the current item. -/
  source : b.regs 3 = src
  /-- The destination is the current header. -/
  dest : if i = 0 then b.regs 0 = backup else b.regs 13 = cell i ∧ b.regs 14 = backup
  /-- The end of the original stack was spilled. -/
  last : readLE b.mem (sp + 1904#64) 8 = stop
  /-- The loop has an item to copy. -/
  more : stop ≠ src

/-- The header of the first index is the start of the array. -/
theorem cell_zero : cell 0 = backup := by decide

/-- A nonempty item leads to its allocation request. -/
theorem Head.request (h : Head i src stop b) (code : CopyCode b.mem) (legal : i < 1000)
    (item : SourceItem b.mem src buf xs) (full : xs ≠ []) :
    ∃ c, Pending i src xs.length b c := by
  have pos : 0 < xs.length := List.length_pos_of_ne_nil full
  have read : UserSpan permissions.readable (b.regs 3) 24 := by
    rw [h.source]
    exact readable (item.header.2.trans (by decide))
  have out := cellWrite legal
  obtain ⟨tls, top, bp, err⟩ := h.caller
  have finish {c : State} (path : CheckedTrace permissions b c)
      (pc : c.pc = coreAMD64VerifyScriptBase + 0x2cf370) (fs : c.fsBase = b.fsBase)
      (rsp : c.regs 4 = sp + 1864) (rbp : c.regs 5 = sp + 2624) (status : c.regs 15 = b.regs 15)
      (old : c.regs 3 = b.regs 3) (dst : c.regs 13 = cell i) (vec : c.regs 14 = backup)
      (len : c.regs 12 = word xs.length) (arg : c.regs 7 = word xs.length)
      (link : readLE c.mem (c.regs 4) 8 = coreAMD64VerifyScriptBase + 1342)
      (ret : UserSpan permissions.readable (c.regs 4) 8)
      (mem : c.mem = storeLE 8 (StackCopy.cleared b.mem (cell i)) (sp + 1864#64)
        (coreAMD64VerifyScriptBase + 1342)) : Pending i src xs.length b c := by
    have loc : c.pc = coreAMD64OperatorNewBase := pc
    refine ⟨path, ⟨pc, ?_, loc ▸ allocEx, rsp, by rw [rsp]; decide, ret, link, arg⟩,
      ⟨fs.trans tls, rbp, status.trans err⟩, ⟨old.trans h.source, dst, vec⟩, len, mem⟩
    rw [loc]
    exact Eval.preserve path code.allocator allocEx
  by_cases first : i = 0
  · subst first
    have dest : b.regs 0 = cell 0 := h.dest.trans cell_zero.symm
    have run := requestCopyPayload (f := b.flags) (fs := b.fsBase) (n := xs.length) (buf := buf)
      code.text (readable (by decide)) (writable (by decide) (by decide)) top bp
      (by rw [h.last, h.source]; exact h.more) read (by rw [dest]; exact out) pos item.bound
      (by rw [h.source]; exact item.holds.1.1) (by rw [h.source]; exact item.holds.1.2.1)
      (by decide) codeEx
    have pc : b.pc = coreAMD64VerifyScriptBase + 1302 := h.pc
    rw [← pc] at run
    obtain ⟨_, c, path, pc, fs, rsp, rbp, status, old, dst, vec, len, arg, link, ret, mem⟩ := run
    rw [dest] at mem
    exact ⟨c, finish path pc fs rsp rbp status old (dst.trans dest) (vec.trans h.dest) len arg
      link ret mem⟩
  have pc := h.pc
  have dest := h.dest
  rw [ite_eq_right first] at pc dest
  have run := backupAgain (f := b.flags) (fs := b.fsBase) (n := xs.length) (buf := buf)
    code.text (readable (by decide)) (writable (by decide) (by decide)) top bp
    read (by rw [dest.1]; exact out) pos item.bound
    (by rw [h.source]; exact item.holds.1.1) (by rw [h.source]; exact item.holds.1.2.1)
    (by decide) codeEx
  rw [← pc] at run
  obtain ⟨_, c, path, pc, fs, rsp, rbp, status, old, dst, vec, len, arg, link, ret, mem⟩ := run
  rw [dest.1] at mem
  exact ⟨c, finish path pc fs rsp rbp status old (dst.trans dest.1) (vec.trans dest.2) len arg
    link ret mem⟩

/-- An empty item goes straight to the second length test. -/
theorem Head.skip (h : Head i src stop b) (code : CopyCode b.mem) (legal : i < 1000)
    (item : SourceItem b.mem src buf []) :
    ∃ c, CheckedTrace permissions b c ∧ c.pc = coreAMD64VerifyScriptBase + 1345 ∧
      (c.fsBase = 0x6000 ∧ Live sp (registers 9) c.regs) ∧ c.regs 3 = src ∧
      c.regs 13 = cell i ∧ c.regs 14 = backup ∧ c.regs 12 = 0 ∧ c.regs 1 = 0 ∧
      c.mem = StackCopy.cleared b.mem (cell i) := by
  have read : UserSpan permissions.readable (b.regs 3) 24 := by
    rw [h.source]
    exact readable (item.header.2.trans (by decide))
  have out := cellWrite legal
  have buf0 := item.null rfl
  have head := item.holds.1
  rw [buf0] at head
  obtain ⟨tls, top, bp, err⟩ := h.caller
  by_cases first : i = 0
  · subst first
    have dest : b.regs 0 = cell 0 := h.dest.trans cell_zero.symm
    have run := copyNull (f := b.flags) (fs := b.fsBase) code.text (readable (by decide)) bp
      (by rw [h.last, h.source]; exact h.more) read (by rw [dest]; exact out)
      (by rw [h.source]; exact head.1) (by rw [h.source]; exact head.2.1) codeEx
    have pc : b.pc = coreAMD64VerifyScriptBase + 1302 := h.pc
    rw [← pc] at run
    obtain ⟨_, c, path, pc, fs, rsp, rbp, status, old, dst, vec, len, val, mem⟩ := run
    rw [dest] at mem
    exact ⟨c, path, pc, ⟨fs.trans tls, rsp.trans top, rbp, status.trans err⟩,
      old.trans h.source, dst.trans dest, vec.trans h.dest, len, val, mem⟩
  have pc := h.pc
  have dest := h.dest
  rw [ite_eq_right first] at pc dest
  have run := backupAgainNull (f := b.flags) (fs := b.fsBase) code.text
    read (by rw [dest.1]; exact out) (by rw [h.source]; exact head.1)
    (by rw [h.source]; exact head.2.1) codeEx
  rw [← pc] at run
  obtain ⟨_, c, path, pc, fs, rsp, rbp, status, old, dst, vec, len, val, mem⟩ := run
  rw [dest.1] at mem
  exact ⟨c, path, pc, ⟨fs.trans tls, rsp.trans top, rbp.trans bp, status.trans err⟩,
    old.trans h.source, dst.trans dest.1, vec.trans dest.2, len, val, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
