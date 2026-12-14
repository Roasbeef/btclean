import BtcLean.Impl.ISA.X86.VerifyZeroNops
import BtcLean.Impl.ISA.X86.EvalOverFailure

/-!
  # The failed locking call at x86-64 VerifyScript offset 523

  When the locking interpreter returns false the verifier bypasses
  the top-element test. At offset 1216 it saves two bounds for
  destruction, then skips the empty backup stack.

  Checked claims:
  * The failed call reaches the main stack destructor with a false
    result and without writing a new status.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VectorFrame (zeroAdd)
open Eval (CountFailure countError)
open Eval.Numeric (Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary ret err data stop fresh buf cap : Word} {s t u : State}
  {live remaining : Word → Prop} {holds : Memory → Prop} {response : State → Option State}
  {op : UInt8} {n : Nat} {occupied allocated code : Word}

private def failureBytes := isa_region coreAMD64VerifyScript 1216 43

/-- The failed locking call saves the backup bounds here. -/
def failureCode := failureBytes.val

/-- The failure branch is a 43-byte region of the linked verifier. -/
theorem failureCode_eq : failureCode = region coreAMD64VerifyScript 1216 43 :=
  failureBytes.property

private theorem enterFailure (mapped : Mapped base part m)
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

private theorem saveBackup (mapped : Mapped base failureCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp fresh occupied false r) (backup : Backup m sp)
    (valid : (base + -571).toNat < 2 ^ 47) (ex : UserSpan p.executable base failureCode.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + -571 ∧ t.fsBase = fs ∧ Leaving sp fresh occupied false t.regs ∧
      t.regs 14 = 0 ∧ readLE t.mem (sp + 1928#64) 8 = 0 ∧ Framed m t.mem sp 1968) := by
  have bp := leave.2.1
  obtain ⟨first, last, bound⟩ := backup
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, first, last]
  have save := Spend.xSlot (off := 1928#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), save, ?_⟩
  have current := Eval.mapStore (v := 0) mapped ex save
  x86_block current
  simp (disch := decide) only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    DisjointRead.read_field, bound, BitVec.reduceSub]
  have size := Spend.xSlot (off := 1952#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), size, ?_⟩
  have final := Eval.mapStore (v := 0) current ex size
  x86_block final
  refine ⟨valid, _, .refl, ?_, rfl, leave, rfl, ?_,
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))⟩
  · rfl
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]

private theorem skipBackup (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632)
    (leave : Leaving sp fresh occupied false r)
    (first : r 14 = 0) (last : readLE m (sp + 1928#64) 8 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 645, r, f, m, fs⟩ (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ Leaving sp fresh occupied false t.regs ∧
      t.mem = m) := by
  have bp := leave.2.1
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [last, first, ite_eq_left (by decide)]
  x86_block mapped
  rw [first, ite_eq_left (by decide)]
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, leave, rfl⟩

/-- When the locking interpreter returns false, the verifier skips
the backup vector and enters the main destructor with the occupied
end and the interpreter's original status. -/
theorem routeFailure
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (link : t.pc = base + 523) (thread : t.fsBase = fs) (regs : GetOp.Restored s.regs t.regs)
    (no : t.regs 0 = 0) (header : Core.Output.Header t.mem (s.regs 7) fresh occupied allocated)
    (again : report t.mem (r 9) code = t.mem)
    (mapped : Mapped base part t.mem) (ex : UserSpan p.executable base part.size)
    (tail : Mapped (base + 1216) failureCode t.mem)
    (exec : UserSpan p.executable (base + 1216) failureCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (backup : Backup t.mem sp) :
    CheckedArrives p t (fun u =>
      u.pc = base + 750 ∧ u.fsBase = fs ∧ Leaving sp fresh occupied false u.regs ∧
      Routed t.mem u.mem sp (r 9) code) := by
  obtain ⟨_, _, top, bp, _, dst, _⟩ := call
  obtain ⟨rsp, _, rbp, _⟩ := regs
  obtain ⟨pc, rs, fl, mem, seg⟩ := t
  dsimp only at link thread rsp rbp no header mapped tail backup again ⊢
  subst pc seg
  rw [dst] at header
  rw [top, BitVec.add_assoc] at rsp
  have valid : (base + 1216).toNat < 2 ^ 47 := by
    simpa using (exec.2 0 (by decide +kernel)).1
  obtain ⟨initial, ⟨pc, regs, g, heap, seg⟩, run, addr, tls, same, leave⟩ :=
    enterFailure (fs := fs) (f := fl) mapped access rsp (rbp.trans bp) no header valid ex
  dsimp only at addr tls same leave
  subst pc seg heap
  have offset : base + 1216 + -571 = base + 645 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨_, ⟨pc, ys, flags, out, seg⟩, path, dest, thread, live, first, last, frame⟩ :=
    saveBackup (fs := fs) (f := g) tail access write leave backup
      (by rw [offset]; exact (ex.2 645 (by decide +kernel)).1) exec
  dsimp only at dest thread live first last frame
  rw [offset] at dest
  rw [VectorFrame.addZero] at path
  subst pc seg
  obtain ⟨_, u, more, exit, tls, leaving, writes⟩ :=
    skipBackup (fs := fs) (f := flags) (Eval.preserve path mapped ex) access live first last ex
  refine ⟨initial, u, run.trans (path.trans more), exit, tls, leaving,
    mem, fun _ _ _ => rfl, rfl, ?_⟩
  rw [writes, again]
  exact frame

private theorem repeated (done : CountFailure holds live r m low sp fs err ret fresh t) :
    report t.mem err 6 = t.mem := by
  obtain ⟨out, eq, _⟩ := done.writes
  rw [eq]
  funext x
  by_cases nz : err = 0
  · simp only [report, countError, nz, ↓reduceIte]
  simp only [report, countError, nz, ↓reduceIte, storeLE]
  split <;> rfl

/-- After the failing interpreter returns false the verifier skips
the empty backup vector and reaches destruction of the main stack.
The operation count error remains in place. -/
theorem routeCount
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : CountFailure holds live s.regs s.mem low sp fs (r 9) (base + 523) fresh t)
    (mapped : Mapped base part t.mem) (ex : UserSpan p.executable base part.size)
    (tail : Mapped (base + 1216) failureCode t.mem)
    (exec : UserSpan p.executable (base + 1216) failureCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (backup : Backup t.mem sp) :
    CheckedArrives p t (fun u =>
      u.pc = base + 750 ∧ u.fsBase = fs ∧ Leaving sp fresh (fresh + 24) false u.regs ∧
      Routed t.mem u.mem sp (r 9) 6) := by
  have again := repeated done
  obtain ⟨link, thread, regs, no, _, header, _, _⟩ := done
  exact routeFailure call link thread regs no header again mapped ex tail exec access write backup

end BtcLean.Impl.ISA.X86.Verify
