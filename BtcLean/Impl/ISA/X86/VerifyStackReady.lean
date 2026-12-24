import BtcLean.Impl.ISA.X86.VerifyStackHead
import BtcLean.Impl.ISA.X86.VerifyBackupSetup

/-!
  # Measuring an item of the x86-64 stack copy

  After the allocation the verifier writes the new header and measures the
  source again. The second length selects an inline byte or the library.

  Checked claims:
  * The header has the exact capacity of the item before any byte is copied.
  * The setup changes only the current header.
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

variable {i n : Nat} {src buf : Word} {b c t : State} {xs : List UInt8}

/-- Register and memory facts after measuring the original payload twice. -/
structure Ready (i : Nat) (src buf : Word) (n : Nat) (s : State) : Prop where
  /-- The second measurement selects the inline or the library path. -/
  pc : s.pc = coreAMD64VerifyScriptBase + (if n = 1 then 1673 else 1386)
  /-- The second test on the inline path consumes these flags. -/
  flags : s.flags = .compare true (word n) 1
  /-- The verifier still has its own stack and error register. -/
  caller : s.fsBase = 0x6000 ∧ Live sp (registers 9) s.regs
  /-- Both cursors point at the current item. -/
  slots : s.regs 3 = src ∧ s.regs 13 = cell i ∧ s.regs 14 = backup
  /-- The new storage, the source pointer and the length are loaded. -/
  args : s.regs 1 = area i ∧ s.regs 6 = buf ∧ s.regs 12 = word n
  /-- The new header is empty with the requested capacity. -/
  header : Output.Header s.mem (cell i) (area i) (area i) (area i + word n)

/-- The allocator's return leads to the new header and the source bounds
select the inline or the bulk path. -/
theorem Pending.ready (h : Pending i src xs.length b c) (legal : i < 1000)
    (grant : Granted 1342 (area i) xs.length c t) (item : SourceItem b.mem src buf xs)
    (full : xs ≠ []) (code : CopyCode b.mem) :
    ∃ s, CheckedTrace permissions t s ∧ Ready i src buf xs.length s ∧ Kept i b.mem s.mem := by
  have now := (item.after fun a n at' => h.kept.pool legal at').holds.1
  have mapped := (code.kept legal h.kept).text
  rw [← grant.memory] at mapped now
  have saved := grant.keep.2.2.2.1
  have old := (saved 3 (by decide)).trans h.slots.1
  have phase := backupSetup (f := t.flags) (fs := t.fsBase) (buf := buf) mapped
    ((saved 12 (by decide)).trans h.size) (List.length_pos_of_ne_nil full) item.bound
    ((saved 13 (by decide)).trans h.slots.2.1) grant.value
    (by rw [old]; exact readable (item.header.2.trans (by decide))) (cellWrite legal)
    (by rw [old]; exact cellAway legal item.header.2) (by rw [old]; exact now.1)
    (by rw [old]; exact now.2.1) codeEx
  rw [← grant.pc] at phase
  obtain ⟨_, s, trace, pc, tls, mem, rsp, rbp, err, srcReg, dest, vec, out, arg, len, cmp⟩ :=
    phase
  refine ⟨s, trace, ⟨pc, cmp, ⟨tls.trans (grant.keep.2.2.1.trans h.caller.1),
    rsp.trans grant.rsp, rbp.trans ((saved 5 (by decide)).trans h.caller.2.1),
    err.trans ((saved 15 (by decide)).trans h.caller.2.2)⟩, ⟨srcReg.trans old, dest,
    vec.trans ((saved 14 (by decide)).trans h.slots.2.2)⟩, ⟨out, arg, len⟩, ?_⟩, ?_⟩
  · rw [mem]
    exact backupHeader_fields ..
  apply h.kept.trans
  rw [mem, grant.memory]
  exact fun _ _ _ _ gap => backupHeader_frame _ _ _ _ _ _ gap

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
