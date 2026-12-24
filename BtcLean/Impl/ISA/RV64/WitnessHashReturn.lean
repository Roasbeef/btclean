import BtcLean.Impl.ISA.RV64.WitnessHashFramed
import BtcLean.Impl.ISA.RV64.WitnessHashCall
import BtcLean.Impl.ISA.RV64.Call

/-!
  # The return of an RV64 version-zero SignatureHash call

  The epilogue compares the saved guard with the current one. It then
  reloads the result pointer, the link and twelve callee-saved
  registers and releases the frame.

  Checked claims:
  * With the saved slots and the guard intact, control returns to the
    caller's link with the callee-saved registers restored.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536




variable {p : Permissions} {sp cell guard : Word} {m : Memory} {g r : Nat → Word}

/-- With the guard intact the routine continues at the epilogue. -/
private theorem check (env : Env p sp m) (top : g 2 = sp) (held : Kept m sp guard r)
    (got : DataAccess p.readable 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE m cell 8 = guard) :
    CheckedArrives p ⟨here + 788#64, g, m⟩ (fun t =>
      t.pc = here + 810#64 ∧ t.mem = m ∧ t.regs 2 = sp ∧ t.regs 3 = g 3 ∧ t.regs 4 = g 4) := by
  have code : Mapped here coreRV64SignatureHash m := env.text.1
  have ex := env.text.2
  have own : readLE m (sp + 712) 8 = guard := held.guard
  replace got : DataAccess p.readable (here + 7026854#64) 8 := got
  replace link : readLE m (here + 7026854#64) 8 = cell := link
  rv_window code ex
  simp only [top, link, own, same]
  refine ⟨got, env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl⟩

/-- The epilogue returns to the caller. -/
theorem leave (env : Env p sp m) (top : g 2 = sp) (held : Kept m sp guard r)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨here + 810#64, g, m⟩ (fun t =>
      t.pc = r 1 ∧ t.mem = m ∧ t.regs 2 = sp + 832#64 ∧ t.regs 10 = r 10 ∧
      ∀ j ∈ saved, t.regs j = if j = 3 ∨ j = 4 then g j else r j) := by
  have code : Mapped here coreRV64SignatureHash m := env.text.1
  have exec : Need (some p) (fun p => TextAccess p here coreRV64SignatureHash.size) :=
    Need.some.mpr env.text.2
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 14 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, ra, a0, -⟩ := regs
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl, a0, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨trivial, trivial, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩

/-- From the guard check the routine returns to the caller. -/
theorem finish (env : Env p sp m) (top : g 2 = sp) (held : Kept m sp guard r)
    (got : DataAccess p.readable 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE m cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (fixed : g 3 = r 3 ∧ g 4 = r 4) :
    ∃ u, CheckedTrace p ⟨here + 788#64, g, m⟩ u ∧ u.pc = r 1 ∧ u.mem = m ∧
      u.regs 2 = sp + 832#64 ∧ u.regs 10 = r 10 ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨⟨pc, q, mem⟩, path, rfl, rfl, top', gp, tp⟩ := check env top held got link live same
  obtain ⟨before, u, more, -, last, rpc, rmem, rtop, res, regs⟩ := leave env top' held even
  refine ⟨u, path.trans (more.tail last), rpc, rmem, rtop, res, fun j mem => ?_⟩
  rw [regs j mem]
  split
  · next h =>
    rcases h with rfl | rfl
    · exact gp.trans fixed.1
    · exact tp.trans fixed.2
  · rfl

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
