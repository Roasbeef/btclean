import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBulk

/-!
  # Finishing one saved item and comparing the new cursors

  At +1400 the measured byte count still belongs to the current
  item. The verifier adds it to the returned allocation and stores
  the finish word before it tests the saved end of the source array.

  Checked claims:
  * The first item reaches +1428 and the second reaches +1637.
  * The selected slot has exact length, capacity and payload bytes.
  * The other header and every earlier protected allocation survive.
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

/-- The register and memory state at the end of one checked copy. -/
structure Advanced (second : Bool) (bytes : List UInt8) (u : State) : Prop where
  /-- The comparison selects the next iteration or installation. -/
  pc : u.pc = coreAMD64VerifyScriptBase + (if second then 1637 else 1428)
  /-- The caller, status pointer and thread remain live. -/
  caller : u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs
  /-- Both cursors have advanced by one header. -/
  slots : u.regs 3 = source second + 24 ∧ u.regs 13 = cursor second + 24 ∧ u.regs 14 = vector
  /-- The new header has no spare space and its bytes equal the original item. -/
  item : Output.Holds u.mem (cursor second) (buffer second)
    (buffer second + word bytes.length) bytes

variable {bytes : List UInt8} {m : Memory}

/-- Either transfer supplies the original array bound and reaches
the correct loop continuation with the populated slot intact. -/
theorem Copied.advance (h : Copied second ptr bytes.length s t)
    (ready : Ready second ptr bytes.length s)
    (code : Mapped coreAMD64VerifyScriptBase verdictCode s.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size)
    (small : bytes.length ≤ 520)
    (sourceBytes : ∀ i, ∀ hi : i < bytes.length, s.mem (ptr + word i) = bytes[i].toBitVec)
    (stop : readLE s.mem (sp + 1904#64) 8 = Core.SequencePool.headers 2 + 48) :
    ∃ u, CheckedTrace permissions t u ∧ Advanced second bytes u ∧ Kept second s.mem u.mem := by
  have text := h.kept.mapped (earlier second (initial (held (by decide +kernel))))
    (separate (by decide) (by decide +kernel) (by decide)) code
  have endAt := (h.kept _ _ (earlier second (initial (held (by decide))))
    (separate (by decide) (by decide) (by decide))).trans stop
  have run := backupAdvance (fs := t.fsBase) (f := t.flags) text
    (readable (by decide)) h.caller.2.2.1 h.slots.2.1
    (Spend.xSlot (cursorWrite second) (by decide))
    (by cases second <;> exact separate (by decide) (by decide) (by decide)) endAt ex
  rw [← h.pc] at run
  obtain ⟨_, u, trace, pc, tls, mem, rsp, rbp, status, src, dst, base⟩ := run
  rw [h.args.1, h.args.2] at mem
  rw [h.slots.1] at pc src
  have loc : u.pc = coreAMD64VerifyScriptBase + (if second then 1637 else 1428) := by
    rw [pc]
    cases second <;> decide
  obtain ⟨thread, top, frame, err⟩ := h.caller
  have finish : Scan.Framed t.mem u.mem (cursor second) 24 := by
    rw [mem]
    exact Scan.Framed.write (by decide) (fun _ _ _ => rfl)
  have link : DisjointRead (sp + 1864#64) 8 (cursor second) 24 := by
    cases second <;> exact separate (by decide) (by decide) (by decide)
  refine ⟨u, trace, ⟨loc, ⟨tls.trans thread, rsp.trans top, rbp.trans frame, status.trans err⟩,
    ⟨src, dst, base.trans h.slots.2.2⟩, ?_⟩, fun _ _ span gap other =>
      (finish _ _ other).trans (h.kept _ _ span gap)⟩
  have head := ready.header.after (out := t.mem) fun i hi =>
    h.kept _ _ ((headerLive second second).field i 8 hi) (link.field i 8 hi)
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mem]
    exact head.setFinish _
  have apart := (bufferFresh second small).apart (headerLive second second)
  exact (finish.byte apart.flip hi).trans ((h.bytes i hi).trans (sourceBytes i hi))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
