import BtcLean.Impl.ISA.X86.VerifyZero
import BtcLean.Impl.ISA.X86.VerifySavedPairEntry

/-!
  # False CHECKSIG with a live P2SH backup

  The interpreter succeeded, so the verifier reports EVAL_FALSE
  itself. The two saved items still need destruction.

  Checked claims:
  * The checked false branch reports two and prepares a 48-byte backup.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {s t : State} {f : Flags}
  {base sp fs err dst first last : Word}

private theorem reportSaved (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (bp : regs 5 = sp + 2624)
    (slot : regs 15 = err) (status : Status p sp err)
    (cap : readLE m (sp + 2032#64) 8 = dst + 48)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 613, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 632 ∧ t.fsBase = fs ∧ t.regs = put regs 0 (dst + 48) ∧
      t.mem = report m err 2) := by
  have bound : 632 < part.size := by decide +kernel
  x86_block mapped
  simp only [slot, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cap]
  simp only [beq_iff_eq, report]
  split
  · exact ⟨(ex.2 632 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rename_i nonzero
  x86_block mapped
  simp only [zeroAdd, slot, show err + 0 = err from BitVec.add_zero err]
  exact ⟨(status nonzero).1, (ex.2 632 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩

private theorem falseWithPair (mapped : Mapped base part m)
    (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1872) (bp : r 5 = sp + 2624)
    (start : r 13 = first) (stop : r 3 = last)
    (cap : r 0 = dst + 48) (backup : r 14 = dst)
    (end2 : readLE m (sp + 1928#64) 8 = dst + 48)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 632, r, f, m, fs⟩ (fun t =>
      t.pc = base + 645 ∧ t.fsBase = fs ∧ Leaving sp first last false t.regs ∧
      t.regs 14 = dst ∧ readLE t.mem (sp + 1928#64) 8 = dst + 48 ∧
      readLE t.mem (sp + 1952#64) 8 = 48 ∧ Framed m t.mem sp 1968) := by
  have len : dst + 48 - dst = 48 := by rw [BitVec.add_comm dst, BitVec.add_sub_cancel]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, cap, backup, len]
  have save := Spend.xSlot (off := 1952#64) (n := 8) write (by decide)
  refine ⟨save, (ex.2 645 (by decide +kernel)).1, _, .refl, rfl, rfl, ⟨top, bp, start, stop, rfl⟩,
    backup, ?_, Scan.read_eight .., Framed.write (by decide) (fun _ _ _ => rfl)⟩
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), end2]

/-- A false top with two saved items reaches the first destructor
with status two and both original main stack cursors. -/
theorem routeFalseSavedPair (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (status : Status p sp err)
    (backup : Core.Output.Header m (sp + 2016#64) dst (dst + 48) (dst + 48))
    (args : Live sp err r) (start : r 13 = first) (stop : r 3 = last)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 592, r, f, m, fs⟩ (fun t =>
      t.pc = base + 645 ∧ t.fsBase = fs ∧ Leaving sp first last false t.regs ∧
      t.regs 14 = dst ∧ readLE t.mem (sp + 1928#64) 8 = dst + 48 ∧
      readLE t.mem (sp + 1952#64) 8 = 48 ∧ Routed m t.mem sp err 2) := by
  obtain ⟨top, bp, slot⟩ := args
  obtain ⟨begin2, end2, cap⟩ := backup
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at end2 cap
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, begin2, end2]
  have save := Spend.xSlot (off := 1928#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), save, ?_⟩
  have now := Eval.mapStore (v := dst + 48) mapped ex save
  have value : readLE (storeLE 8 m (sp + 1928#64) (dst + 48)) (sp + 2032#64) 8 = dst + 48 := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), cap]
  obtain ⟨_, ⟨pc, regs, g, heap, seg⟩, path, dest, thread, orig, same⟩ :=
    reportSaved (regs := put (put r 0 (dst + 48)) 14 dst) (fs := fs) (f := f)
      now access bp slot status value ex
  dsimp only at dest thread orig same
  subst pc seg regs heap
  have endSlot :
      readLE (report (storeLE 8 m (sp + 1928#64) (dst + 48)) err 2)
        (sp + 1928#64) 8 = dst + 48 := by
    rw [report_read status _ _ _ _ (by decide), Scan.read_eight]
  obtain ⟨_, t, run, addr, tls, leave, arg, lim, len, frame⟩ :=
    falseWithPair (r := put (put (put r 0 (dst + 48)) 14 dst) 0 (dst + 48))
      (fs := fs) (f := g)
      (Eval.preserve path now ex) write top bp start stop rfl rfl endSlot ex
  exact ⟨(ex.2 613 (by decide +kernel)).1, t, path.trans run, addr, tls, leave, arg, lim, len,
    _, Framed.write (by decide) (fun _ _ _ => rfl),
    DisjointRead.read_field _ _ _ _ _ _ _ (by decide), frame⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
