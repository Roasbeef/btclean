import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.CoreTapCheckFrame
import BtcLean.Impl.ISA.RV64.HasherPoint
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The blocks of RV64 XOnlyPubKey::CheckTapTweak

  Checked claims:
  * After a good parse the function computes the tweak and passes it to
    libsecp256k1 with the object and the output key.
  * After a bad parse the result is false.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard key root out parity : Word} {m : Memory}
  {rs : List (Word × Nat)} {g r : Nat → Word} {t : State}

/-- After a failed parse the result is false. -/
theorem parseFailed (h : Point routine sp m rs g 68#64 t) (env : Env routine p sp t.mem)
    (bad : t.regs 10 = 0) :
    CheckedArrives p t (fun u => Point routine sp m rs g 106#64 u ∧ u.mem = t.mem ∧
      u.regs 15 = 0) := by
  rv_tap_open h env t here coreRV64XOnlyCheckTapTweak as r mem top kept change code ex
  replace bad : r 10 = 0 := bad
  rv_window code ex
  simp (config := { decide := true }) only [bad, ↓reduceIte]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- After a good parse the tweak is computed for the key and the root. -/
theorem hashSite (h : Point routine sp m rs g 68#64 t) (env : Env routine p sp t.mem)
    (good : t.regs 10 = 1) (keyAt : g 8 = key) (rootAt : g 18 = root) :
    CheckedArrives p t (fun u => u.pc = coreRV64ComputeTapTweakHashBase ∧ u.mem = t.mem ∧
      u.regs 1 = here + 86#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = put g 23 (sp + 8#64) j) ∧ u.regs 10 = sp + 8#64 ∧
      u.regs 11 = key ∧ u.regs 12 = root) := by
  rv_tap_open h env t here coreRV64XOnlyCheckTapTweak as r mem top kept change code ex
  replace good : r 10 = 1 := good
  have r8 : r 8 = key := (kept 8 (by decide)).trans keyAt
  have r18 : r 18 = root := (kept 18 (by decide)).trans rootAt
  rv_window code ex
  simp (config := { decide := true }) only [good, ↓reduceIte]
  rv_window code ex
  exact ⟨_, .refl, rfl, rfl, rfl, top, by rv_writes kept with [put_apply, top],
    congrArg (· + 8) top, r8, r18⟩

/-- The tweak, the object, the output key and its parity are passed to
libsecp256k1. -/
theorem tweakSite (h : Point routine sp m rs g 86#64 t) (env : Env routine p sp t.mem)
    (outAt : g 20 = out) (parityAt : g 9 = parity) (obj : g 22 = sp + 40#64)
    (hash : g 23 = sp + 8#64) (slotAt : g 21 = coreRV64SecpContextSlotBase)
    (slot : Span p.readable coreRV64SecpContextSlotBase 8)
    (ctx : readLE t.mem coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives p t (fun u => u.pc = coreRV64SecpXOnlyTweakCheckBase ∧ u.mem = t.mem ∧
      u.regs 1 = here + 102#64 ∧ u.regs 2 = sp ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.regs 10 = coreRV64SecpContextBase ∧ u.regs 11 = out ∧ u.regs 12 = parity ∧
      u.regs 13 = sp + 40#64 ∧ u.regs 14 = sp + 8#64) := by
  rv_tap_open h env t here coreRV64XOnlyCheckTapTweak as r mem top kept change code ex
  have r9 : r 9 = parity := (kept 9 (by decide)).trans parityAt
  have r20 : r 20 = out := (kept 20 (by decide)).trans outAt
  have r21 : r 21 = coreRV64SecpContextSlotBase := (kept 21 (by decide)).trans slotAt
  have r22 : r 22 = sp + 40#64 := (kept 22 (by decide)).trans obj
  have r23 : r 23 = sp + 8#64 := (kept 23 (by decide)).trans hash
  rv_window code ex
  simp only [r21, ctx]
  exact ⟨⟨by decide, slot⟩, _, .refl, by dsimp only; decide, rfl, rfl, top, by rv_saved kept, rfl,
    r20, r9, r22, r23⟩

/-- With the guard intact the function continues at the epilogue. The result
of libsecp256k1 becomes a Boolean first. -/
private theorem check (called ok : Bool)
    (h : Point routine sp m rs g (if called then 102#64 else 106#64) t)
    (env : Env routine p sp t.mem) (own : readLE t.mem (sp + 104#64) 8 = guard)
    (global : g 19 = cell) (live : DataAccess p.readable cell 8)
    (same : readLE t.mem cell 8 = guard)
    (res : t.regs (if called then 10 else 15) = if ok then 1 else 0) :
    CheckedArrives p t (fun u => Point routine sp m rs g 118#64 u ∧ u.mem = t.mem ∧
      u.regs 15 = if ok then 1 else 0) := by
  rv_tap_open h env t here coreRV64XOnlyCheckTapTweak as r mem top kept change code ex
  replace own : readLE mem (sp + 104) 8 = guard := own
  replace res : r (if called then 10 else 15) = if ok then 1 else 0 := res
  have r19 : r 19 = cell := (kept 19 (by decide)).trans global
  cases called
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true] at res ⊢
    rv_window code ex
    simp only [top, r19, own, same]
    refine ⟨env.get (by decide), live, ?_⟩
    simp only [BitVec.xor_self]
    refine ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, ?_⟩
  · exact res
  · cases ok <;> simp [put_apply, res]

/-- The epilogue returns the result pointer to the caller. -/
private theorem leave (h : Point routine sp m rs g 118#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 192#64 ∧
      u.regs 10 = t.regs 15 ∧ ∀ j ∈ saved, u.regs j = r j) := by
  rv_tap_open h env t here coreRV64XOnlyCheckTapTweak as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p here coreRV64XOnlyCheckTapTweak.size) :=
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
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl,
    trivial, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, s5, s6, s7, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- From the guard check the function returns to the caller. -/
theorem finish (called ok : Bool)
    (h : Point routine sp m rs g (if called then 102#64 else 106#64) t)
    (env : Env routine p sp t.mem) (held : Kept t.mem sp guard r) (global : g 19 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = r j)
    (res : t.regs (if called then 10 else 15) = if ok then 1 else 0) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 192#64 ∧
      u.regs 10 = (if ok then 1 else 0) ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨u, path, pt, mem, val⟩ := check called ok h env held.guard global live same res
  obtain ⟨before, v, more, -, last, pc, vmem, top, out, regs⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), pc, vmem.trans mem, top, out.trans val, regs⟩

end BtcLean.Impl.ISA.RV64.CoreTapCheck
