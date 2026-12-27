import BtcLean.Impl.ISA.RV64.CacheAgingSweep

/-!
  # The code that ages Core's signature cache on RV64

  The insertion of an entry calls this function first. The function counts down
  and now and then marks old entries as free.

  Checked claims:
  * The function returns to its caller. It changes its stack block, the
    counter, the marks and the ages. It changes no entry.
-/

namespace BtcLean.Impl.ISA.RV64.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open Eval.WitnessHash (codeAway saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard x a b : Word}
  {base m : Memory} {r : Nat → Word} {t : State} {i : Nat} {lib : Library} {post : State → Prop}

/-- After the loops the code reads the next value of the counter. -/
theorem settle (h : At p sp T I cell guard base r (live r T cell x a b) 198#64 t) :
    CheckedArrives p t (At p sp T I cell guard base r (live r T cell x a b) 200#64) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have load := h.world.load 292#64 4 (by decide) (by decide)
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have first : q 9 + 84 = T.place + 292#64 := by rw [r9, BitVec.add_assoc]; rfl
  rv_block code 200
  rw [first]
  exact ⟨load, _, .refl, { keepH with
    pc := rfl
    top := top
    live := by rv_writes kept with [put_apply, live] }⟩

/-- A counter that is not zero counts down. -/
theorem down (h : At p sp T I cell guard base r (live r T cell x a b) 252#64 t) :
    CheckedArrives p t (At p sp T I cell guard base r (live r T cell x a b) 200#64) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  rv_block code 200
  exact ⟨_, .refl, { keepH with
    pc := rfl
    top := top
    live := by rv_writes kept with [put_apply, live] }⟩

/-- The code stores the counter. -/
theorem store (h : At p sp T I cell guard base r (live r T cell x a b) 200#64 t) :
    CheckedArrives p t (At p sp T I cell guard base r (live r T cell x a b) 202#64) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have write := h.world.store 288#64 4 (by decide) (by decide)
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have first : q 9 + 80 = T.place + 288#64 := by rw [r9, BitVec.add_assoc]; rfl
  rv_block code 202
  rw [first]
  have keep : Changes (spots sp [] ++ [T.counter]) mem
      (storeLE 4 mem (T.place + 288#64) (q 15)) := storeLE_changes
  exact ⟨write, _, .refl, keepH.next (os := []) touched_moving
    ⟨rfl, top, by rv_saved kept⟩ keep (by decide) (by simp)⟩

/-- The stack guard is intact and the function returns. -/
theorem leave (h : At p sp T I cell guard base r (live r T cell x a b) 202#64 t)
    (even : r 1 &&& ~~~1 = r 1) : ∃ u, CheckedTrace p t u ∧ CallSite (sp + 64#64) r (r 1) u ∧
      Changes (spots sp [frame.zone] ++ touched T) base u.mem := by
  have env := h.env (h.world.linked .epochCheck)
  have open_ := h.world.guardCell.area
  have value := h.world.guardCell.at_
  have round := h.world.round
  have point := h.point
  have held := h.kept
  have keep := h.mem
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  have r18 : q 18 = cell := kept 18 (by decide)
  have stored : readLE mem (sp + 8#64) 8 = guard := held.guard
  replace value : readLE mem cell 8 = guard := value
  change CheckedArrives p _ _
  rv_block code
  rw [top]
  refine ⟨(env.get (o := 8#64) (n := 8) (by decide)), by rw [r18]; exact ⟨round, open_.1⟩, ?_⟩
  rw [r18, value, show sp + 8 = sp + 8#64 from rfl, stored]
  simp (config := { decide := true }) only [BitVec.xor_self, ↓reduceIte, BitVec.reduceAdd]
  rv_block code
  rw [top]
  iterate 6 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨ra, s0, s1, s2, s3, s4, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [2, 8, 9, 18, 19, 20]) : q j = r j := by
    rw [kept j mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    simp [live, no]
  refine ⟨_, .refl, ⟨(congrArg (· &&& ~~~1) ra).trans even, rfl, saved_all.mpr ?_⟩, keep⟩
  simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- The function returns. The entries of the table keep their values. -/
theorem age (srv : Serves lib p T I) (w : World p routine.zone sp T I cell guard m)
    (top : r 2 = sp + 64#64) (place : r 10 = T.place + 208#64) (even : r 1 &&& ~~~1 = r 1)
    (next : ∀ u, CallSite (sp + 64#64) r (r 1) u →
      Changes (spots sp [frame.zone] ++ touched T) m u.mem → Served p lib post u) :
    Served p lib post ⟨here, r, m⟩ := by
  have start {off x : Word} {t : State}
      (pt : Point routine sp (framed m sp guard r) [] (live r T cell x (r 19) (r 20)) off t) :
      At p sp T I cell guard m r (live r T cell x (r 19) (r 20)) off t :=
    Body.start (F := frame) w pt (framed_changes m sp guard r) (by decide)
      (framed_kept m sp guard r)
  have done {x a b : Word} (t : State)
      (h : At p sp T I cell guard m r (live r T cell x a b) 200#64 t) : Served p lib post t := by
    obtain ⟨u, path, h⟩ := store h
    obtain ⟨v, path2, site, keep⟩ := leave h even
    exact .code (path.trans path2) (next v site keep)
  obtain ⟨t, path, c, ⟨-, pt⟩ | ⟨object, pt⟩⟩ := enter w top place
  · obtain ⟨u, path2, h⟩ := down (start pt)
    exact .code (path.trans path2) (done u h)
  · obtain ⟨u, path2, h, index, size, ages⟩ := countStart (start pt) object
    have pos := w.layout.pos
    obtain ⟨v, path3, h, size, ages⟩ := countAll (T.size - 1) 0 (by omega) h index size ages
    obtain ⟨x, path4, h | ⟨h, size, ages⟩⟩ := choose h size ages
    · exact .code (((path.trans path2).trans path3).trans path4) (done x h)
    · refine .code (((path.trans path2).trans path3).trans path4)
        (sweepAll srv (fun u y h => ?_) (T.size - 1) 0 (by omega) h size ages)
      obtain ⟨w, path, h⟩ := settle h
      exact .code path (done w h)

end BtcLean.Impl.ISA.RV64.CacheAging
