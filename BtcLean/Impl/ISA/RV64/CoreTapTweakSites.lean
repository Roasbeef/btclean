import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.CoreTapTweakFrame
import BtcLean.Impl.ISA.RV64.HasherCall
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The blocks of RV64 ComputeTapTweakHash

  Checked claims:
  * The global context is copied and the key is passed to Write.
  * The root is passed to Write, the result to memset and Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapTweak

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Core.Sha (seeded contextWords)
open scoped CoreTap
open CoreTap (word_ access skip)
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard dst key root : Word} {m : Memory}
  {rs : List (Word × Nat)} {g r : Nat → Word} {t : State}

/-- The global context for the TapTweak tag. -/
abbrev tagged : Word := coreRV64HasherTapTweak

/-- The global context is copied. The key is passed to Write. -/
theorem seedSite (h : Point routine sp m rs g 32#64 t) (env : Env routine p sp t.mem)
    (source : Foreign routine p sp tagged 104) (a1 : t.regs 11 = key)
    (a2 : t.regs 12 = root) :
    CheckedArrives p t (fun u => Call routine .write sp
      (put (put g 18 (sp + 112#64)) 9 root) (seeded t.mem sp 112#64 tagged)
      (sp + 112#64) 102#64 u ∧ u.regs 11 = key ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapTweakHash as r mem top kept change code ex
  replace a1 : r 11 = key := a1
  replace a2 : r 12 = root := a2
  have at_ : tagged = here + BitVec.ofNat 64 7120660 := by decide
  have area : Foreign routine p sp (here + BitVec.ofNat 64 7120660) 104 := at_ ▸ source
  rv_window code ex
  rv_seed env code ex here coreRV64ComputeTapTweakHash area with
    [top, BitVec.add_assoc, BitVec.reduceAdd]
  refine Env.put env code (by decide) fun code => ?_
  rv_window code ex
  refine ⟨_, .refl, ⟨rfl, ?_, top, rfl, rfl, ?_⟩, a1, rfl⟩
  swap
  · rv_writes kept with [put_apply, top, a2]
  have from_ (o : Word) : tagged + o = here + (7120660#64 + o) := by
    rw [at_, BitVec.add_assoc]
  simp only [seeded, contextWords, List.foldl_cons, List.foldl_nil, from_, BitVec.add_zero,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

/-- The merkle root is passed to Write. -/
theorem rootSite (h : Point routine sp m rs g 102#64 t) (env : Env routine p sp t.mem)
    (ctx : g 18 = sp + 112#64) (from_ : g 9 = root) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + 112#64) 114#64 u ∧
      u.regs 11 = root ∧ u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapTweakHash as r mem top kept change code ex
  have r18 : r 18 = sp + 112#64 := (kept 18 (by decide)).trans ctx
  have r9 : r 9 = root := (kept 9 (by decide)).trans from_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, r9, rfl⟩

/-- The result is passed to memset. -/
theorem fillSite (h : Point routine sp m rs g 114#64 t) (env : Env routine p sp t.mem)
    (to_ : g 8 = dst) :
    CheckedArrives p t (fun u => Call routine .fill sp g t.mem dst 130#64 u ∧
      u.regs 12 = 32#64) := by
  rv_tap_open h env t here coreRV64ComputeTapTweakHash as r mem top kept change code ex
  have r8 : r 8 = dst := (kept 8 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r8, by rv_saved kept⟩, rfl⟩

/-- The result is passed to Finalize. -/
theorem finalSite (h : Point routine sp m rs g 130#64 t) (env : Env routine p sp t.mem)
    (ctx : g 18 = sp + 112#64) (to_ : g 8 = dst) :
    CheckedArrives p t (fun u => Call routine .finalize sp g t.mem (sp + 112#64) 138#64 u ∧
      u.regs 11 = dst) := by
  rv_tap_open h env t here coreRV64ComputeTapTweakHash as r mem top kept change code ex
  have r18 : r 18 = sp + 112#64 := (kept 18 (by decide)).trans ctx
  have r8 : r 8 = dst := (kept 8 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, r8⟩

/-- With the guard intact the routine continues at the epilogue. -/
private theorem check (h : Point routine sp m rs g 138#64 t) (env : Env routine p sp t.mem)
    (own : readLE t.mem (sp + 216#64) 8 = guard) (global : g 19 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 150#64 u ∧ u.mem = t.mem) := by
  rv_tap_open h env t here coreRV64ComputeTapTweakHash as r mem top kept change code ex
  replace own : readLE mem (sp + 216) 8 = guard := own
  have r19 : r 19 = cell := (kept 19 (by decide)).trans global
  rv_window code ex
  simp only [top, r19, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The epilogue returns the result pointer to the caller. -/
private theorem leave (h : Point routine sp m rs g 150#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1) (to_ : g 8 = dst)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 272#64 ∧
      u.regs 10 = dst ∧ ∀ j ∈ saved, u.regs j = r j) := by
  rv_tap_open h env t here coreRV64ComputeTapTweakHash as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64ComputeTapTweakHash.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 5 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl,
    (kept 8 (by decide)).trans to_, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the routine returns to the caller. -/
theorem finish (h : Point routine sp m rs g 138#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (global : g 19 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (to_ : g 8 = dst)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 272#64 ∧
      u.regs 10 = dst ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem⟩ := check h env held.guard global live same
  obtain ⟨before, v, more, -, last, pc, vmem, top, out, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even to_ rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, out, regs⟩

end BtcLean.Impl.ISA.RV64.CoreTapTweak
