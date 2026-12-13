import BtcLean.Impl.ISA.X86.VerifyCopy

/-!
  # The x86-64 verifier's empty stack test

  Success from the second interpreter is insufficient for an empty
  script pair. VerifyScript compares the main vector pointers and
  reports SCRIPT_ERR_EVAL_FALSE when they are equal.

  Checked claims:
  * The empty pair reaches the rejection branch.
  * The optional error slot receives the integer two.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {s : State} {r regs : Nat → Word} {m heap : Memory} {f : Flags}
  {base bias sp fs canary err : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

local macro "norm " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- The verifier's empty main stack selects the failure path and
the backup stack also has null begin and end pointers. -/
theorem test (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : regs 4 = sp + 1856) (bp : regs 5 = sp + 2624)
    (status : regs 15 = err) (yes : regs 0 = 1) (headers : Stacks sp m)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 523, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 613 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 2624 ∧ t.regs 15 = err ∧
      t.regs 3 = 0 ∧ t.regs 13 = 0 ∧ t.regs 14 = 0 ∧ Framed m t.mem sp 2568 ∧
      readLE t.mem (sp + 1928#64) 8 = 0 ∧ readLE t.mem (sp + 2032#64) 8 = 0) := by
  obtain ⟨_, start, stop, _, begin2, end2, cap⟩ := headers
  have bound : 613 < part.size := by decide +kernel
  x86_block mapped
  norm top bp
  iterate 4 refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [yes, start, stop, ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  norm top bp
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide),
    Spend.xSlot write (by decide), ?_⟩
  rw [begin2, end2]
  refine ⟨(ex.2 613 bound).1, _, .refl, rfl, rfl, bp, status, rfl, rfl, rfl,
    Framed.write (by decide) (fun _ _ _ => rfl), Scan.read_eight .., ?_⟩
  dsimp only
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), cap]

/-- The verifier loads the null backup capacity, writing code two
only if the caller supplied an error pointer. -/
theorem setError (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (bp : regs 5 = sp + 2624)
    (slot : regs 15 = err) (status : Status p sp err)
    (cap : readLE m (sp + 2032#64) 8 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 613, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 632 ∧ t.fsBase = fs ∧ t.regs = put regs 0 0 ∧
      t.mem = report m err 2) := by
  have bound : 632 < part.size := by decide +kernel
  x86_block mapped
  norm slot bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cap]
  simp only [beq_iff_eq, report]
  split
  · exact ⟨(ex.2 632 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rename_i nonzero
  x86_block mapped
  simp only [zeroAdd, slot, show err + 0 = err from BitVec.add_zero err]
  exact ⟨(status nonzero).1, (ex.2 632 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- Cleanup begins with null vector pointers, a null backup end,
the saved caller words and the requested error code. -/
def Failed (base sp fs canary : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 632 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 2624 ∧ t.regs 0 = 0 ∧
  t.regs 3 = 0 ∧ t.regs 13 = 0 ∧ t.regs 14 = 0 ∧
  readLE t.mem (sp + 1928#64) 8 = 0 ∧ Saved t.mem sp canary r ∧
  Preserved sp (r 9) m t.mem ∧ (r 9 ≠ 0 → (readLE t.mem (r 9) 4).truncate 32 = 2)

/-- From the successful second interpreter return the verifier takes
the empty stack branch and reports error two if requested. -/
theorem reject (ctx : Context p s.mem bias sp fs (r 9) canary)
    (done : Back (bias + coreAMD64VerifyScriptBase) sp fs canary r m 523 s) :
    CheckedArrives p s (Failed (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem) := by
  obtain ⟨pc, seg, top, bp, slot, one, _, saved, _, headers⟩ := done
  have path := test (f := s.flags) (fs := fs) ctx.text ctx.read ctx.write
    top bp slot one headers ctx.exec
  have entry : (⟨bias + coreAMD64VerifyScriptBase + 523, s.regs, s.flags, s.mem, fs⟩ : State) =
      s := by rw [← pc, ← seg]
  rw [entry] at path
  obtain ⟨canon, ⟨addr, rs, fl, mem, seg'⟩, check, dest, same, rbp, err, b, c, d, frame,
      end2, cap⟩ := path
  dsimp only at dest same rbp err b c d frame end2 cap
  subst addr seg'
  have now := Eval.preserve check ctx.text ctx.exec
  obtain ⟨_, t, write, loc, fsEq, regsEq, memEq⟩ :=
    setError (f := fl) (fs := fs) now ctx.read rbp err ctx.status cap ctx.exec
  refine ⟨canon, t, check.trans write, loc, fsEq, ?_⟩
  rw [regsEq, memEq]
  refine ⟨rbp, rfl, b, c, d, ?_, ?_, ?_, ?_⟩
  · rw [report_read ctx.status _ _ _ _ (by decide), end2]
  · simp (disch := decide) only [Saved, report_read ctx.status]
    exact saved.after frame
  · exact (Preserved.ofFrame frame (by decide)).trans (report_preserved mem sp (r 9) 2)
  · intro present
    rw [report, ite_eq_right present, readLE_store32]
    rfl

end BtcLean.Impl.ISA.X86.Verify
