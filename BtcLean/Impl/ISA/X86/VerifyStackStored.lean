import BtcLean.Impl.ISA.X86.VerifyStackTransfer
import BtcLean.Impl.ISA.X86.VerifyBackupAdvance
import BtcLean.Impl.ISA.X86.VerifyBackupNullSetup

/-!
  # One iteration of the x86-64 stack copy

  The verifier writes the finish pointer, moves both cursors and compares
  the source cursor with the spilled end of the original stack.

  Checked claims:
  * One iteration copies the item at any legal index, empty or not.
  * It changes nothing outside the CALL slot, the header and the payload
    of that index.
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

variable {i : Nat} {src stop buf : Word} {b s t : State} {xs : List UInt8}

/-- After an iteration the item is stored and the loop either continues
with the next index or leaves for the installation block. -/
structure Stored (i : Nat) (src stop : Word) (xs : List UInt8) (b t : State) : Prop where
  /-- The end cursor decides between the loop head and its exit. -/
  pc : t.pc = coreAMD64VerifyScriptBase + if stop = src + 24 then 1637 else 1428
  /-- The verifier's own registers are live. -/
  caller : t.fsBase = 0x6000 ∧ Live sp (registers 9) t.regs
  /-- Both cursors have advanced by one header. -/
  slots : t.regs 3 = src + 24 ∧ t.regs 13 = cell (i + 1) ∧ t.regs 14 = backup
  /-- The saved vector holds the item with exact capacity. -/
  holds : Output.Holds t.mem (cell i) (place i xs) (place i xs + word xs.length) xs
  /-- Only this item's storage and the CALL slot change. -/
  frame : Kept i b.mem t.mem

/-- The path of one iteration. Only a nonempty item calls the allocator,
and only an item with at least two bytes calls memmove. -/
def ViaItem (i : Nat) (src buf : Word) (xs : List UInt8) (b t : State) : Prop :=
  if xs = [] then CheckedTrace permissions b t
  else ∃ c r s u, Pending i src xs.length b c ∧ Granted 1342 (area i) xs.length c r ∧
    CheckedTrace permissions r s ∧ ViaTransfer i buf xs.length s u ∧
    CheckedTrace permissions u t

private theorem endSlot (legal : i < 1000) (keep : Kept i b.mem s.mem)
    (last : readLE b.mem (sp + 1904#64) 8 = stop) : readLE s.mem (sp + 1904#64) 8 = stop :=
  (keep.low legal (by decide) (separate (by decide) (by decide) (by decide))).trans last

/-- The finish pointer is the last field of the new header. -/
theorem Copied.advance (h : Copied i src buf xs.length s t) (ready : Ready i src buf xs.length s)
    (legal : i < 1000) (full : xs ≠ []) (prior : Kept i b.mem s.mem)
    (item : SourceItem b.mem src buf xs) (code : CopyCode b.mem)
    (last : readLE b.mem (sp + 1904#64) 8 = stop) :
    ∃ u, CheckedTrace permissions t u ∧ Stored i src stop xs b u := by
  have keep : Kept i s.mem t.mem := fun _ _ span link _ => h.kept _ _ span link
  have all := prior.trans keep
  have run := backupAdvance (fs := t.fsBase) (f := t.flags) (code.kept legal all).text
    (readable (by decide)) h.caller.2.2.1 h.slots.2.1
    (Spend.xSlot (cellWrite legal) (by decide))
    ((cellInitial legal (by decide : (sp + 1904#64).toNat + 8 ≤ _)).storeField 8 8 (by decide))
    (endSlot legal all last) codeEx
  rw [← h.pc] at run
  obtain ⟨_, u, trace, pc, tls, mem, rsp, rbp, status, srcReg, dst, base⟩ := run
  rw [h.args.1, h.args.2] at mem
  rw [h.slots.1] at pc srcReg
  obtain ⟨thread, top, frame, err⟩ := h.caller
  have finish : Scan.Framed t.mem u.mem (cell i) 24 := by
    rw [mem]
    exact Scan.Framed.write (by decide) (fun _ _ _ => rfl)
  refine ⟨u, trace, ⟨pc, ⟨tls.trans thread, rsp.trans top, rbp.trans frame, status.trans err⟩,
    ⟨srcReg, dst.trans (RV64.VerifySplitFixture.StackBackup.cell_succ i),
      base.trans h.slots.2.2⟩, ?_, all.trans fun _ _ _ _ other => finish _ _ other⟩⟩
  have live := headerLive legal legal
  have link : DisjointRead (sp + 1864#64) 8 (cell i) 24 :=
    (cellInitial legal (by decide)).flip
  have head := ready.header.after (out := t.mem) fun k hk =>
    h.kept _ _ (live.field k 8 hk) (link.field k 8 hk)
  rw [place, ite_eq_right full]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [mem]
    exact head.setFinish _
  have apart := (areaFresh legal item.bound).apart live
  exact (finish.byte apart.flip hk).trans ((h.bytes k hk).trans
    ((item.after fun a n at' => prior.pool legal at').holds.2 k hk))

/-- One iteration of the linked loop copies the item at the current index. -/
theorem Head.copyItem (h : Head i src stop b) (code : CopyCode b.mem) (legal : i < 1000)
    (item : SourceItem b.mem src buf xs) :
    ∃ t, ViaItem i src buf xs b t ∧ Stored i src stop xs b t := by
  by_cases full : xs = []
  · subst full
    obtain ⟨c, path, pc, caller, srcReg, dst, vec, len, val, mem⟩ := h.skip code legal item
    have first : Kept i b.mem c.mem := by
      rw [mem]
      exact fun _ _ _ _ gap => cleared_frame _ _ _ _ gap
    have here := (item.after fun a n at' => first.pool legal at')
    have head := here.holds.1
    rw [item.null rfl] at head
    have run := backupNullSetup (f := c.flags) (fs := c.fsBase) (code.kept legal first).text
      len dst val (by rw [srcReg]; exact readable (item.header.2.trans (by decide)))
      (cellWrite legal) (by rw [srcReg]; exact cellAway legal item.header.2)
      (by rw [srcReg]; exact head.1) (by rw [srcReg]; exact head.2.1) codeEx
    rw [← pc] at run
    obtain ⟨_, d, more, pc, fs, mem', rsp, rbp, err, srcReg', dst', vec', val', len'⟩ := run
    have second : Kept i c.mem d.mem := by
      rw [mem']
      exact fun _ _ _ _ gap => backupHeader_frame _ _ _ _ _ _ gap
    have both := first.trans second
    obtain ⟨tls, top, bp, status⟩ := caller
    have run := backupAdvance (fs := d.fsBase) (f := d.flags) (code.kept legal both).text
      (readable (by decide)) (rbp.trans bp) dst' (Spend.xSlot (cellWrite legal) (by decide))
      ((cellInitial legal (by decide : (sp + 1904#64).toNat + 8 ≤ _)).storeField 8 8 (by decide))
      (endSlot legal both h.last) codeEx
    rw [← pc] at run
    obtain ⟨_, u, last, pc, fs', mem'', rsp', rbp', status', src', dest', base⟩ := run
    rw [val', len'] at mem''
    rw [srcReg'.trans srcReg] at pc src'
    refine ⟨u, by rw [ViaItem, ite_eq_left rfl]; exact (path.trans more).trans last,
      ⟨pc, ⟨fs'.trans (fs.trans tls), rsp'.trans (rsp.trans top), rbp'.trans (rbp.trans bp),
        status'.trans (err.trans status)⟩,
      ⟨src', dest'.trans (RV64.VerifySplitFixture.StackBackup.cell_succ i),
        base.trans (vec'.trans vec)⟩, ⟨?_, by simp⟩, both.trans ?_⟩⟩
    · rw [mem'', mem', place, ite_eq_left rfl]
      exact (backupHeader_fields c.mem (cell i) 0 0).setFinish _
    · rw [mem'']
      exact fun _ _ _ _ gap => Scan.Framed.write (by decide) (fun _ _ _ => rfl) _ _ gap
  have pos := List.length_pos_of_ne_nil full
  obtain ⟨c, pending⟩ := h.request code legal item full
  have reply := payload pending.call pending.slots.2.1 legal pos item.bound
  obtain ⟨s, setup, ready, prior⟩ := pending.ready legal reply item full code
  obtain ⟨t, copied⟩ := ready.copy (code.kept legal prior) legal (item.bytes full) pos item.bound
  obtain ⟨u, last, done⟩ := copied.advance ready legal full prior item code h.last
  exact ⟨u, by rw [ViaItem, ite_eq_right full];
               exact ⟨c, _, s, t, pending, reply, setup, copied.path, last⟩, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
