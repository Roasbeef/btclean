import BtcLean.Impl.ISA.RV64.CacheAging
import BtcLean.Impl.ISA.RV64.CacheInsertHeld

/-!
  # The first call of the insertion into Core's signature cache on RV64

  Checked claims:
  * The insertion runs the code that ages the table. The entries keep their
    values.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CacheTables
open Core (CacheImports CacheTable)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r f : Nat → Word} {t : State} {lib : Library} {post : State → Prop}

/-- The stack block of the call. -/
abbrev deep : Word × Nat := (18446744073709547456#64, 4160)

/-- The insertion ages the table. -/
theorem ageTable (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (live r f T sp cell) 48#64 t)
    (object : t.regs 10 = T.place + 208#64)
    (next : ∀ u, At p sp T I cell guard base r (live r f T sp cell) 52#64 u →
      Changes (spots sp [deep] ++ CacheAging.touched T) t.mem u.mem → Served p lib post u) :
    Served p lib post t := by
  have env := h.env (h.world.linked .insert)
  have arrive : CheckedArrives p t (fun u =>
      Calling sp (live r f T sp cell) t.mem CacheAging.here (here + 52#64) u ∧
        u.regs 10 = T.place + 208#64) := by
    have point := h.point
    rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
    rv_window code ex
    exact ⟨_, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, object⟩
  obtain ⟨u, path, call, object⟩ := arrive
  refine .code path ?_
  have shape : sp + 18446744073709551552#64 + 64#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have nested := h.world.nested (d := 18446744073709551552#64)
    (y := CacheAging.routine.zone) (by decide) (by decide)
  obtain ⟨pc, q, mem⟩ := u
  obtain rfl : pc = CacheAging.here := call.pc
  obtain rfl : mem = t.mem := call.mem
  refine CacheAging.age srv nested (call.top.trans shape.symm) object
    (by rw [show q 1 = here + 52#64 from call.link]; decide) fun v site keep => ?_
  rw [shape] at site
  replace keep : Changes (spots sp [deep] ++ CacheAging.touched T) t.mem v.mem := by
    refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
      subst mem
      refine ⟨(sp + deep.1, deep.2), by simp [spots], ?_⟩
      rw [BitVec.add_assoc]
      exact .refl
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  have site2 : CallSite sp (live r f T sp cell) (here + 52#64) v :=
    ⟨site.pc.trans call.link, site.top, fun j mem => (site.kept j mem).trans (call.kept j mem)⟩
  exact next v (h.next (fun _ mem => mem) site2 keep (by decide) CacheAging.touched_moving) keep

end BtcLean.Impl.ISA.RV64.CacheInsert
