import BtcLean.Impl.ISA.RV64.CheckSchnorrSites

/-!
  # The return of RV64 CheckSchnorrSignature

  Every path reaches the guard check and the epilogue.

  Checked claims:
  * With the saved slots and the guard intact, control returns to the
    caller's link with the callee-saved registers restored.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard : Word} {m : Memory} {rs : List (Word × Nat)}
  {g r : Nat → Word} {t : State}

/-- With the guard intact the function continues at the epilogue. An error
block sets the false result first. -/
private theorem guardSite (ok : Bool)
    (h : Point routine sp m rs g (if ok then 102#64 else 100#64) t)
    (env : Env routine p sp t.mem) (own : readLE t.mem (sp + 120#64) 8 = guard)
    (global : g 21 = cell) (live : DataAccess p.readable cell 8)
    (same : readLE t.mem cell 8 = guard) (res : ok = true → t.regs 10 = 1) :
    CheckedArrives p t (fun u => Point routine sp m rs g 116#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = if ok then 1 else 0) := by
  check_open h env t as r mem top kept change code ex
  replace own : readLE mem (sp + 120) 8 = guard := own
  have r21 : r 21 = cell := (kept 21 (by decide)).trans global
  cases ok
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    rv_window code ex
    simp only [top, r21, own, same]
    refine ⟨env.get (by decide), live, ?_⟩
    simp only [BitVec.xor_self]
    refine ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, ?_⟩
  · rfl
  · exact res rfl

/-- The epilogue returns to the caller. -/
private theorem leave (h : Point routine sp m rs g 116#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 208#64 ∧
      u.regs 10 = t.regs 10 ∧ ∀ j ∈ saved, u.regs j = r j) := by
  check_open h env t as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64CheckSchnorrSignature.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 9 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s7, s6, s5, s4, s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl, trivial, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, s5, s6, s7, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the function returns to the caller. -/
theorem finish (ok : Bool) (h : Point routine sp m rs g (if ok then 102#64 else 100#64) t)
    (env : Env routine p sp t.mem) (held : Kept t.mem sp guard r) (global : g 21 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j)
    (res : ok = true → t.regs 10 = 1) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 208#64 ∧
      u.regs 10 = (if ok then 1 else 0) ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem, val⟩ := guardSite ok h env held.guard global live same res
  obtain ⟨before, v, more, -, last, pc, vmem, top, out, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, out.trans val, regs⟩

end BtcLean.Impl.ISA.RV64.CheckSchnorr
