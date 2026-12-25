import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.CompareLibrary
import BtcLean.Impl.ISA.RV64.CoreTapBranchFrame
import BtcLean.Impl.ISA.RV64.HasherCall
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The blocks of RV64 ComputeTapbranchHash

  Checked claims:
  * The global context is copied and the children are passed to memcmp.
  * The smaller child is passed to Write before the other one.
  * The result is passed to memset and Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapBranch

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreTap (word_ access skip)
open Core.Sha (seeded contextWords)
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard dst : Word} {m : Memory}
  {rs : List (Word × Nat)} {g r : Nat → Word} {t : State}

/-- The global context for the TapBranch tag. -/
abbrev tagged : Word := coreRV64HasherTapBranch

/-- The live registers from the comparison to the epilogue. -/
def live (g : Nat → Word) (sp cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 12 else if j = 9 then g 14 else if j = 18 then g 10
    else if j = 19 then sp + 32#64 else if j = 20 then g 11 else if j = 21 then g 13
    else if j = 22 then cell else g j

/-- The global context is copied. Both children have 32 bytes and are
passed to memcmp. -/
theorem seedSite (h : Point routine sp m rs (early r sp cell) 40#64 t)
    (env : Env routine p sp t.mem) (source : Foreign routine p sp tagged 104)
    (args : t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13)
    (one : r 12 = 32#64) (two : r 14 = 32#64) :
    CheckedArrives p t (fun u => u.pc = Compare.base ∧
      u.mem = seeded t.mem sp 32#64 tagged ∧ u.regs 1 = here + 130#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = live r sp cell j) ∧ u.regs 10 = r 11 ∧ u.regs 11 = r 13 ∧
      u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as q mem top kept change code ex
  replace args : q 10 = r 10 ∧ q 11 = r 11 ∧ q 12 = r 12 ∧ q 13 = r 13 := args
  obtain ⟨a0, a1, a2, a3⟩ := args
  have r19 : q 19 = sp + 32#64 := kept 19 (by decide)
  have r9 : q 9 = 32#64 := (kept 9 (by decide)).trans two
  rw [one] at a2
  have at_ : tagged = here + BitVec.ofNat 64 7113784 := by decide
  have area : Foreign routine p sp (here + BitVec.ofNat 64 7113784) 104 := at_ ▸ source
  rv_window code ex
  rv_seed env code ex here coreRV64ComputeTapbranchHash area with
    [top, r19, BitVec.add_assoc, BitVec.reduceAdd]
  rv_store env code ex here coreRV64ComputeTapbranchHash with
    [top, r19, r9, a2, BitVec.add_assoc, BitVec.reduceAdd]
  simp (config := { decide := true }) only [r9, ↓reduceIte]
  rv_window code ex
  rv_window code ex
  refine ⟨_, .refl, by dsimp only; decide, ?_, rfl, top, ?_, a1, a3, rfl⟩
  · have from_ (o : Word) : tagged + o = here + (7113784#64 + o) := by
      rw [at_, BitVec.add_assoc]
    simp only [seeded, contextWords, List.foldl_cons, List.foldl_nil, from_, BitVec.add_zero,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    rfl
  · have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [9, 19, 22]) : q j = r j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      simpa [early, no] using kept j mem
    refine saved_all.mpr ?_
    exact ⟨old 3 (by decide) (by decide), old 4 (by decide) (by decide), one.symm,
      r9.trans two.symm, a0, r19, a1, a3, kept 22 (by decide), old 23 (by decide) (by decide),
      old 24 (by decide) (by decide), old 25 (by decide) (by decide),
      old 26 (by decide) (by decide), old 27 (by decide) (by decide)⟩

/-- The sign of the comparison selects the first child for Write. -/
theorem orderSite (h : Point routine sp m rs g 130#64 t) (env : Env routine p sp t.mem)
    (ctx : g 19 = sp + 32#64) (one : g 8 = 32#64) (two : g 9 = 32#64)
    (wide : ((t.regs 10).truncate 32).signExtend 64 = t.regs 10) :
    CheckedArrives p t (fun u =>
      if ((t.regs 10).truncate 32).toInt < 0 then
        Call routine .write sp g t.mem (sp + 32#64) 228#64 u ∧ u.regs 11 = g 20 ∧
          u.regs 12 = 32#64
      else Call routine .write sp g t.mem (sp + 32#64) 150#64 u ∧ u.regs 11 = g 21 ∧
          u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as r mem top kept change code ex
  replace wide : ((r 10).truncate 32).signExtend 64 = r 10 := wide
  have r19 : r 19 = sp + 32#64 := (kept 19 (by decide)).trans ctx
  have r8 : r 8 = 32#64 := (kept 8 (by decide)).trans one
  have r9 : r 9 = 32#64 := (kept 9 (by decide)).trans two
  have r20 : r 20 = g 20 := kept 20 (by decide)
  have r21 : r 21 = g 21 := kept 21 (by decide)
  rv_window code ex
  by_cases zero : r 10 = 0
  · simp (config := { decide := true }) only [zero, ↓reduceIte]
    rv_window code ex
    simp (config := { decide := true }) only [r8, r9, ↓reduceIte]
    rv_window code ex
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r19, by rv_writes kept with [put_apply]⟩, r21, r9⟩
  have some : (r 10 != 0) = true := by simpa using zero
  simp only [some, ↓reduceIte]
  rv_window code ex
  have sign : (r 10).toInt = ((r 10).truncate 32).toInt := by
    conv_lhs => rw [← wide]
    exact BitVec.toInt_signExtend_of_le (by decide)
  have zero_ : BitVec.toInt (0 : Word) = 0 := by decide
  simp only [sign, zero_, decide_eq_true_eq]
  by_cases neg : ((r 10).truncate 32).toInt < 0
  · simp only [neg, ↓reduceIte]
    rv_window code ex
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r19, by rv_saved kept⟩, r20, r8⟩
  · simp only [neg, ↓reduceIte]
    rv_window code ex
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r19, by rv_saved kept⟩, r21, r9⟩

/-- The second child is passed to Write in either order. -/
theorem secondSite (less : Bool)
    (h : Point routine sp m rs g (if less then 228#64 else 150#64) t)
    (env : Env routine p sp t.mem) (ctx : g 19 = sp + 32#64) (one : g 8 = 32#64)
    (two : g 9 = 32#64) :
    CheckedArrives p t (fun u =>
      Call routine .write sp g t.mem (sp + 32#64) (if less then 238#64 else 160#64) u ∧
        u.regs 11 = (if less then g 21 else g 20) ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as r mem top kept change code ex
  have r19 : r 19 = sp + 32#64 := (kept 19 (by decide)).trans ctx
  have r8 : r 8 = 32#64 := (kept 8 (by decide)).trans one
  have r9 : r 9 = 32#64 := (kept 9 (by decide)).trans two
  have r20 : r 20 = g 20 := kept 20 (by decide)
  have r21 : r 21 = g 21 := kept 21 (by decide)
  cases less
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    rv_window code ex
  · exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r19, by rv_saved kept⟩, r20, r8⟩
  · exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r19, by rv_saved kept⟩, r21, r9⟩

/-- Both orders continue at the same block. -/
theorem jumpSite (h : Point routine sp m rs g 238#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 160#64 u ∧ u.mem = t.mem) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The result is passed to memset. -/
theorem fillSite (h : Point routine sp m rs g 160#64 t) (env : Env routine p sp t.mem)
    (to_ : g 18 = dst) :
    CheckedArrives p t (fun u => Call routine .fill sp g t.mem dst 176#64 u ∧
      u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as r mem top kept change code ex
  have r18 : r 18 = dst := (kept 18 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r18, by rv_saved kept⟩, rfl⟩

/-- The result is passed to Finalize. -/
theorem finalSite (h : Point routine sp m rs g 176#64 t) (env : Env routine p sp t.mem)
    (ctx : g 19 = sp + 32#64) (to_ : g 18 = dst) :
    CheckedArrives p t (fun u => Call routine .finalize sp g t.mem (sp + 32#64) 184#64 u ∧
      u.regs 11 = dst) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as r mem top kept change code ex
  have r19 : r 19 = sp + 32#64 := (kept 19 (by decide)).trans ctx
  have r18 : r 18 = dst := (kept 18 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r19, by rv_saved kept⟩, r18⟩

/-- With the guard intact the routine continues at the epilogue. -/
private theorem check (h : Point routine sp m rs g 184#64 t) (env : Env routine p sp t.mem)
    (own : readLE t.mem (sp + 136#64) 8 = guard) (global : g 22 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 196#64 u ∧ u.mem = t.mem) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as r mem top kept change code ex
  replace own : readLE mem (sp + 136) 8 = guard := own
  have r22 : r 22 = cell := (kept 22 (by decide)).trans global
  rv_window code ex
  simp only [top, r22, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The epilogue returns the result pointer to the caller. -/
private theorem leave (h : Point routine sp m rs g 196#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1) (to_ : g 18 = dst)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 208#64 ∧
      u.regs 10 = dst ∧ ∀ j ∈ saved, u.regs j = r j) := by
  rv_tap_open h env t here coreRV64ComputeTapbranchHash as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64ComputeTapbranchHash.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 8 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s6, s5, s4, s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl,
    (kept 18 (by decide)).trans to_, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, s5, s6, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the routine returns to the caller. -/
theorem finish (h : Point routine sp m rs g 184#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (global : g 22 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (to_ : g 18 = dst)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 208#64 ∧
      u.regs 10 = dst ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem⟩ := check h env held.guard global live same
  obtain ⟨before, v, more, -, last, pc, vmem, top, out, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even to_ rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, out, regs⟩

end BtcLean.Impl.ISA.RV64.CoreTapBranch
