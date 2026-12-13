import BtcLean.Impl.ISA.X86.EvalCopyReturn
import BtcLean.Impl.ISA.X86.VerifyPositiveSpend

/-!
  # The false top item in the x86-64 verifier

  A successful OP_0 leaves a nonempty stack with an empty last item.
  The verifier evaluates the item, sets SCRIPT_ERR_EVAL_FALSE and
  skips the unallocated backup vector before destroying the main stack.

  Checked claims:
  * A single empty item selects the linked false branch.
  * A false top item and null backup enter cleanup with code two.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open Eval.Copy (Success)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {s t : State} {f : Flags}
  {base sp fs err low fresh first last : Word} {live : Word → Prop}

/-- The caller recovers the verifier registers from EvalScript and
the linked Boolean test sees the empty item as false. -/
theorem testZero (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Success p live s.regs s.mem low sp fs (r 9) (base + 523) fresh t)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped base truthCode t.mem) (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p t (TopChoice base sp fs (r 9) fresh (fresh + 24) t.mem false) := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨_, _, top, bp, status, dst, _⟩ := call
  obtain ⟨ret, thread, ⟨rsp, _, rbp, _, _, _, errReg⟩, ok, vector, header, item, _⟩ := done
  dsimp only at ret thread rsp rbp errReg ok header item mapped ⊢
  subst pc seg
  rw [dst] at header
  rw [top, BitVec.add_assoc] at rsp
  have view : ScriptRange heap 0 0 [] := ⟨by decide, by decide, item.2⟩
  have read : UserSpan p.readable 0 0 := ⟨by decide, fun i hi => by omega⟩
  exact singleItem mapped access write rsp (rbp.trans bp) (errReg.trans status) ok
    header vector.1.2.1 item.1.1 item.1.2.1 view read ex

private theorem falseTail (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1872) (bp : r 5 = sp + 2624)
    (start : r 13 = first) (stop : r 3 = last)
    (cap : r 0 = 0) (backup : r 14 = 0) (end2 : readLE m (sp + 1928#64) 8 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 632, r, f, m, fs⟩ (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ Leaving sp first last false t.regs ∧
      Framed m t.mem sp 1968) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, cap, backup]
  have save := Spend.xSlot (off := 1952#64) (n := 8) write (by decide)
  refine ⟨save, ?_⟩
  have now := Eval.mapStore (v := 0) mapped ex save
  x86_block now
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), end2, backup, ite_eq_left (by decide)]
  x86_block now
  rw [backup, ite_eq_left (by decide)]
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, ⟨top, bp, start, stop, rfl⟩,
    Framed.write (by decide) (fun _ _ _ => rfl)⟩

/-- With a null backup the false branch writes status two if requested.
The two stack cursors live through the jump to main stack cleanup. -/
theorem routeFalse (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (status : Status p sp err) (backup : Backup m sp)
    (args : Live sp err r) (start : r 13 = first) (stop : r 3 = last)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 592, r, f, m, fs⟩ (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ Leaving sp first last false t.regs ∧
      Routed m t.mem sp err 2) := by
  obtain ⟨top, bp, slot⟩ := args
  obtain ⟨begin2, end2, cap⟩ := backup
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, begin2, end2]
  have save := Spend.xSlot (off := 1928#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), save, ?_⟩
  have now := Eval.mapStore (v := 0) mapped ex save
  have value : readLE (storeLE 8 m (sp + 1928#64) 0) (sp + 2032#64) 8 = 0 := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), cap]
  obtain ⟨_, ⟨pc, regs, g, heap, seg⟩, path, dest, thread, orig, same⟩ :=
    setError (regs := put (put r 0 0) 14 0) (fs := fs) (f := f) now access bp slot status value ex
  dsimp only at dest thread orig same
  subst pc seg regs heap
  have endSlot : readLE (report (storeLE 8 m (sp + 1928#64) 0) err 2) (sp + 1928#64) 8 = 0 := by
    rw [report_read status _ _ _ _ (by decide), Scan.read_eight]
  obtain ⟨_, t, run, addr, tls, leave, frame⟩ :=
    falseTail (r := put (put (put r 0 0) 14 0) 0 0) (fs := fs) (f := g)
      (Eval.preserve path now ex) access write top bp start stop rfl rfl endSlot ex
  exact ⟨(ex.2 613 (by decide +kernel)).1, t, path.trans run, addr, tls, leave,
    _, Framed.write (by decide) (fun _ _ _ => rfl),
    DisjointRead.read_field _ _ _ _ _ _ _ (by decide), frame⟩

/-- A singleton empty item takes the false branch before any witness
or template checks. Only the 24-byte stack allocation needs release. -/
theorem finishZero {canary ret : Word} {remaining : Word → Prop}
    {response : State → Option State}
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Success p live s.regs s.mem low sp fs (r 9) (base + 523) fresh t)
    (mapped : Mapped base truthCode t.mem) (ex : UserSpan p.executable base truthCode.size)
    (env : Cleanup p remaining base sp fs canary ret r t.mem)
    (status : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span remaining (r 9) 4)
    (backup : Backup t.mem sp) (away : Outside sp (r 9) fresh 24)
    (release : ∀ u, CheckedTrace p t u → u.pc = base + 750 →
      Releases p remaining response base sp fresh 0 0 u) :
    ThroughCleanup p remaining response base sp fresh 0 0 t
      (Decided r remaining t.mem sp fs ret 2 false) := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, path, dest, same, tls, args, stop, start, _⟩ :=
    testZero call done env.access env.write mapped ex
  dsimp only at dest same tls args stop start
  subst pc mem seg
  obtain ⟨_, u, run, addr, thread, leave, route⟩ :=
    routeFalse (f := flags) (fs := fs) env.code.1 env.access env.write status backup args
      start stop env.code.2.1
  obtain ⟨_, _, _, _, alloc, header, item, _⟩ := done
  obtain ⟨_, _, _, _, _, dst, _⟩ := call
  rw [dst] at header
  have one : OneItem p t.mem sp fresh 0 0 :=
    ⟨alloc.1.1, alloc.1.2.1, singleLimit header, item.1.1, item.1.2.2⟩
  exact returnDecision env status keep one away (path.trans run) addr thread leave route
    (release u (path.trans run) addr)

end BtcLean.Impl.ISA.X86.Verify
