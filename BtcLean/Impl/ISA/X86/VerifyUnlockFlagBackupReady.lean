import BtcLean.Impl.ISA.X86.VerifyBackupAdvance
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupArea

/-!
  # The P2SH backup source at the copy branch

  Both sizes use the same two vector cursors and the freshly
  allocated buffer. The compared length survives the flag test.

  Checked claims:
  * The pending CALL and allocation preserve the current source.
  * The checked branch selects the copy route by the measured length.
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

/-- Register and memory facts after measuring the original payload twice. -/
structure Ready (second : Bool) (ptr : Word) (n : Nat) (s : State) : Prop where
  /-- The second measurement selects the inline or library path. -/
  pc : s.pc = coreAMD64VerifyScriptBase + (if n = 1 then 1673 else 1386)
  /-- The second test on the inline path consumes these flags. -/
  flags : s.flags = .compare true (word n) 1
  /-- The verifier still has its own stack and error register. -/
  caller : s.fsBase = 0x6000 ∧ Live sp (registers 9) s.regs
  /-- Both current cursors point at the active item. -/
  slots : s.regs 3 = source second ∧ s.regs 13 = cursor second ∧ s.regs 14 = vector
  /-- The source pointer and length are loaded from the original vector. -/
  args : s.regs 1 = buffer second ∧ s.regs 6 = ptr ∧ s.regs 12 = word n
  /-- The new allocation is empty with the requested capacity. -/
  header : Output.Header s.mem (cursor second) (buffer second)
    (buffer second) (buffer second + word n)

/-- The pending request touches only the cleared slot and link word. -/
theorem Pending.kept (h : Pending second n b c) : Kept second b.mem c.mem := by
  have erase : Scan.Framed b.mem (StackCopy.cleared b.mem (cursor second)) (cursor second) 24 := by
    unfold StackCopy.cleared
    iterate 3 apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  intro a k _ link gap
  rw [h.memory, link.read_store, erase _ _ gap]

/-- The allocator's return leads to a real header and the two
actual source bounds determine the inline or bulk path. -/
theorem Pending.ready (h : Pending second n b c) (pos : 0 < n) (small : n ≤ 520)
    (grant : Granted 1342 (buffer second) n c t)
    (src : Output.Header b.mem (source second) ptr (ptr + word n) (ptr + word n))
    (code : Mapped coreAMD64VerifyScriptBase verdictCode b.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size) :
    ∃ s, CheckedTrace permissions t s ∧ Ready second ptr n s ∧ Kept second b.mem s.mem := by
  have link : DisjointRead (sp + 1864#64) 8 (source second) 24 := by
    cases second <;> exact separate (by decide) (by decide) (by decide)
  have dst : DisjointRead (cursor second) 24 (source second) 24 := by
    cases second <;> exact separate (by decide) (by decide) (by decide)
  have start : Span (occupied vector) (source second) 24 := by
    apply RV64.EngineWitness.interval (by cases second <;> decide)
    intro x _ upper
    exact .inl (lt_of_lt_of_le upper (by cases second <;> decide))
  have now := src.after (out := c.mem) fun i hi =>
    h.kept.prior _ _ (start.field i 8 hi) (link.field i 8 hi)
  have mapped := Eval.preserve h.path code ex
  rw [← grant.memory] at mapped now
  have saved := grant.keep.2.2.2.1
  have old := (saved 3 (by decide)).trans h.slots.1
  have phase := backupSetup (f := t.flags) (fs := t.fsBase) (buf := ptr) mapped
    ((saved 12 (by decide)).trans h.size) pos small ((saved 13 (by decide)).trans h.slots.2.1)
    grant.value (by rw [old]; exact sourceRead second) (cursorWrite second)
    (by rw [old]; exact dst) (by rw [old]; exact now.1) (by rw [old]; exact now.2.1) ex
  rw [← grant.pc] at phase
  obtain ⟨_, s, trace, pc, tls, mem, rsp, rbp, err, srcReg, dest, vec, out, buf, len, cmp⟩ :=
    phase
  refine ⟨s, trace, ⟨pc, cmp, ⟨tls.trans (grant.keep.2.2.1.trans h.caller.1),
    rsp.trans grant.rsp, rbp.trans ((saved 5 (by decide)).trans h.caller.2.1),
    err.trans ((saved 15 (by decide)).trans h.caller.2.2)⟩, ⟨srcReg.trans old, dest,
    vec.trans ((saved 14 (by decide)).trans h.slots.2.2)⟩, ⟨out, buf, len⟩, ?_⟩, ?_⟩
  · rw [mem]
    exact backupHeader_fields ..
  apply h.kept.trans
  rw [mem, grant.memory]
  exact fun _ _ _ _ gap => backupHeader_frame _ _ _ _ _ _ gap

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
