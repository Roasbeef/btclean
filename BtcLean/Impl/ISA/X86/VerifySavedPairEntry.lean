import BtcLean.Impl.ISA.X86.VerifyOverBranch

/-!
  # The failed interpreter spills both saved bounds

  On the enabled P2SH path both saved slots have been populated.
  The failure jump copies the occupied end and computes the saved
  allocation size before entering the destructor at +645.

  Checked claims:
  * A false EvalScript return reaches the linked failure branch.
  * A saved pair has a 48-byte allocation and two slots to destroy.
  * The saved bounds and main cursors are live at the same +645 entry.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base sp fs dst : Word}

variable {fresh occupied allocated : Word} {s t : State}
  {code : Word}

private theorem enterRejected (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624)
    (no : r 0 = 0) (stack : Core.Output.Header m (sp + 1984#64) fresh occupied allocated)
    (valid : (base + 1216).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 523, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1216 ∧ t.fsBase = fs ∧ t.mem = m ∧
      Leaving sp fresh occupied false t.regs) := by
  have start := stack.1
  have last := stack.2.1
  rw [BitVec.add_assoc] at last
  change readLE m (sp + 1992#64) 8 = occupied at last
  x86_block mapped
  simp only [top, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [no, start, last, ite_eq_left (by decide)]
  exact ⟨valid, _, .refl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl⟩

private theorem saveRejected (mapped : Mapped base failureCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp fresh occupied false r)
    (backup : Core.Output.Header m (sp + 2016#64) dst (dst + 48) (dst + 48))
    (valid : (base + -571).toNat < 2 ^ 47) (ex : UserSpan p.executable base failureCode.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + -571 ∧ t.fsBase = fs ∧ Leaving sp fresh occupied false t.regs ∧
      t.regs 14 = dst ∧ readLE t.mem (sp + 1928#64) 8 = dst + 48 ∧
      readLE t.mem (sp + 1952#64) 8 = 48 ∧ Framed m t.mem sp 1968) := by
  have bp := leave.2.1
  obtain ⟨first, last, bound⟩ := backup
  rw [BitVec.add_assoc] at last bound
  change readLE m (sp + 2024#64) 8 = dst + 48 at last
  change readLE m (sp + 2032#64) 8 = dst + 48 at bound
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, first, last]
  have save := Spend.xSlot (off := 1928#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), save, ?_⟩
  have current := Eval.mapStore (v := dst + 48) mapped ex save
  x86_block current
  simp (disch := decide) only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    DisjointRead.read_field, bound]
  have size := Spend.xSlot (off := 1952#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), size, ?_⟩
  have len : dst + 48 - dst = 48 := by rw [BitVec.add_comm dst, BitVec.add_sub_cancel]
  rw [len]
  have final := Eval.mapStore (v := 48) current ex size
  x86_block final
  refine ⟨valid, _, .refl, ?_, rfl, leave, rfl, ?_, Scan.read_eight ..,
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))⟩
  · rfl
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]

/-- A false interpreter result with two saved items reaches
+645 with both original stack bounds, a 48-byte release size
and the caller's existing error status. -/
theorem routeSavedPairFailure
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (link : t.pc = base + 523) (thread : t.fsBase = fs) (regs : GetOp.Restored s.regs t.regs)
    (no : t.regs 0 = 0) (header : Core.Output.Header t.mem (s.regs 7) fresh occupied allocated)
    (again : report t.mem (r 9) code = t.mem)
    (mapped : Mapped base part t.mem) (ex : UserSpan p.executable base part.size)
    (tail : Mapped (base + 1216) failureCode t.mem)
    (exec : UserSpan p.executable (base + 1216) failureCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (backup : Core.Output.Header t.mem (sp + 2016#64) dst (dst + 48) (dst + 48)) :
    CheckedArrives p t (fun u =>
      u.pc = base + 645 ∧ u.fsBase = fs ∧ Leaving sp fresh occupied false u.regs ∧
      u.regs 14 = dst ∧ readLE u.mem (sp + 1928#64) 8 = dst + 48 ∧
      readLE u.mem (sp + 1952#64) 8 = 48 ∧ Routed t.mem u.mem sp (r 9) code) := by
  obtain ⟨_, _, top, bp, _, argument, _⟩ := call
  obtain ⟨rsp, _, rbp, _⟩ := regs
  obtain ⟨pc, rs, fl, mem, seg⟩ := t
  dsimp only at link thread rsp rbp no header mapped tail backup again ⊢
  subst pc seg
  rw [argument] at header
  rw [top, BitVec.add_assoc] at rsp
  have valid : (base + 1216).toNat < 2 ^ 47 := by
    simpa using (exec.2 0 (by decide +kernel)).1
  obtain ⟨initial, ⟨pc, regs, g, heap, seg⟩, run, addr, tls, same, leave⟩ :=
    enterRejected (fs := fs) (f := fl) mapped access rsp (rbp.trans bp) no header valid ex
  dsimp only at addr tls same leave
  subst pc seg heap
  have offset : base + 1216 + -571 = base + 645 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨_, ⟨pc, ys, flags, out, seg⟩, path, dest, thread, live, first, last, length, frame⟩ :=
    saveRejected (fs := fs) (f := g) tail access write leave backup
      (by rw [offset]; exact (ex.2 645 (by decide +kernel)).1) exec
  dsimp only at dest thread live first last length frame
  rw [offset] at dest
  rw [VectorFrame.addZero] at path
  refine ⟨initial, _, run.trans path, dest, thread, live, first, last, length,
    mem, fun _ _ _ => rfl, rfl, ?_⟩
  rw [again]
  exact frame

end BtcLean.Impl.ISA.X86.Verify
