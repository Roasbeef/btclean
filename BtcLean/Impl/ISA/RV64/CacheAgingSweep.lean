import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CacheAgingCount

/-!
  # The second loop that ages Core's signature cache on RV64

  The loop marks the entries of the older generation as free and moves the
  others to the older generation.

  Checked claims:
  * The loop ends. It changes only the marks and the ages.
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
  {base : Memory} {r : Nat → Word} {t : State} {i : Nat} {lib : Library} {post : State → Prop}

/-- With many entries of the newer generation the second loop starts. Otherwise
the function only sets the counter. -/
theorem choose (h : At p sp T I cell guard base r (live r T cell 0 a b) 110#64 t)
    (size : t.regs 12 = word T.size) (ages : t.regs 13 = T.epochs) :
    CheckedArrives p t (fun u =>
      At p sp T I cell guard base r (live r T cell 0 a b) 200#64 u ∨
      (At p sp T I cell guard base r (live r T cell (word 0) 1 1) 140#64 u ∧
        u.regs 12 = word T.size ∧ u.regs 13 = T.epochs)) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have load := h.world.load 292#64 4 (by decide) (by decide)
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  replace size : q 12 = word T.size := size
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have many : word T.size ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [Core.CacheIndex.value small] at this
    exact absurd this (by simpa using pos.ne')
  have first : q 9 + 84 = T.place + 292#64 := by rw [r9, BitVec.add_assoc]; rfl
  rv_window code ex
  simp only [first]
  refine ⟨load, ?_⟩
  generalize BitVec.signExtend 64 (BitVec.truncate 32 (readLE mem (T.place + 292#64) 4)) = limit
  split
  · rv_window code ex
    split
    · exact ⟨_, .refl, .inl { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }⟩
    · rv_window code ex
      exact ⟨_, .refl, .inl { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }⟩
  · rv_window code ex
    simp only [size, beq_iff_eq, many, ↓reduceIte]
    rv_block code 140
    exact ⟨_, .refl, .inr ⟨{ keepH with
      pc := rfl
      top := top
      live := by rv_writes kept with [put_apply, live] }, size, ages⟩⟩

/-- The next round of the loop reads the address of the ages. -/
theorem sweepHead (h : At p sp T I cell guard base r (live r T cell x a b) 138#64 t)
    (size : t.regs 12 = word T.size) :
    CheckedArrives p t (fun u => At p sp T I cell guard base r (live r T cell x a b) 140#64 u ∧
      u.regs 12 = word T.size ∧ u.regs 13 = T.epochs) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have ages := h.world.fields.epochsAt
  have load := h.world.load 248#64 8 (by decide) (by decide)
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  replace size : q 12 = word T.size := size
  replace ages : readLE mem (T.place + 248#64) 8 = T.epochs := ages
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have first : q 9 + 40 = T.place + 248#64 := by rw [r9, BitVec.add_assoc]; rfl
  rv_block code 140
  rw [first, ages]
  exact ⟨load, _, .refl, { keepH with
    pc := rfl
    top := top
    live := by rv_writes kept with [put_apply, live] }, size, rfl⟩

/-- The loop handles one entry. -/
theorem sweepStep (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (live r T cell (word i) 1 1) 140#64 t)
    (size : t.regs 12 = word T.size) (ages : t.regs 13 = T.epochs) (lt : i < T.size)
    (next : ∀ u, i + 1 < T.size →
      At p sp T I cell guard base r (live r T cell (word (i + 1)) 1 1) 138#64 u →
      u.regs 12 = word T.size → Served p lib post u)
    (last : ∀ u x, At p sp T I cell guard base r (live r T cell x 1 1) 198#64 u →
      Served p lib post u) : Served p lib post t := by
  have env := h.env (h.world.linked .epochCheck)
  have small := h.world.layout.small
  have marks := h.world.fields.marksAt
  have age := h.world.epoch lt
  have load := h.world.load 240#64 8 (by decide) (by decide)
  have up : ((word i + 1).truncate 32).signExtend 64 = word (i + 1) :=
    Core.CacheIndex.next (by omega)
  have far : (word (i + 1)).toNat = i + 1 := Core.CacheIndex.value (by omega)
  have total : (word T.size).toNat = T.size := Core.CacheIndex.value small
  have arrive : CheckedArrives p t (fun u =>
      (Changes [(T.epochs + word (8 * (i / 64)), 8)] t.mem u.mem ∧ u.regs 12 = word T.size ∧
        (CallSite sp (live r T cell (word (i + 1)) 1 1) (here + 138#64) u ∧ i + 1 < T.size ∨
          CallSite sp (live r T cell (word (i + 1)) 1 1) (here + 198#64) u)) ∨
      (Calling sp (live r T cell (word i) 1 1) t.mem CacheTableCode.fetchOr.base (here + 190#64) u ∧
        u.regs 10 = T.marks + word (i / 8))) := by
    have point := h.point
    rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
    replace size : q 12 = word T.size := size
    replace ages : q 13 = T.epochs := ages
    replace marks : readLE mem (T.place + 240#64) 8 = T.marks := marks
    have r8 : q 8 = word i := kept 8 (by decide)
    have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
    have second : q 9 + 32 = T.place + 240#64 := by rw [r9, BitVec.add_assoc]; rfl
    have place : ((word i).truncate 32 >>> 6).signExtend 64 <<< 3 + T.epochs =
        T.epochs + word (8 * (i / 64)) := by
      rw [Core.CacheIndex.epoch (lt.trans small)]; exact BitVec.add_comm ..
    rv_window code ex
    simp only [ages, r8, place]
    refine ⟨age.1, ?_⟩
    split
    · rv_window code ex
      refine ⟨age.2, ?_⟩
      generalize ((q 20 <<< (word i &&& 63).toNat ^^^ -1) &&&
        readLE mem (T.epochs + word (8 * (i / 64))) 8) = v
      have keep : Changes [(T.epochs + word (8 * (i / 64)), 8)] mem
        (storeLE 8 mem (T.epochs + word (8 * (i / 64))) v) := storeLE_changes
      change CheckedArrives p ⟨_, _, storeLE 8 mem (T.epochs + word (8 * (i / 64))) v⟩ _
      generalize storeLE 8 mem (T.epochs + word (8 * (i / 64))) v = heap at keep ⊢
      replace code := keep.mapped (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem; exact codeAway age.2.2 ex.2) code
      rv_window code ex
      simp only [r8, size, up, far, total, decide_eq_true_eq]
      by_cases more : i + 1 < T.size
      · rw [ite_eq_right (by omega)]
        exact ⟨_, .refl, .inl ⟨keep, size, .inl ⟨⟨rfl, top, by
          rv_writes kept with [put_apply, live]⟩, more⟩⟩⟩
      · rw [ite_eq_left (by omega)]
        exact ⟨_, .refl, .inl ⟨keep, size, .inr ⟨rfl, top, by
          rv_writes kept with [put_apply, live]⟩⟩⟩
    · rv_window code ex
      simp only [second, marks, r8, Core.CacheIndex.mark (lt.trans small)]
      refine ⟨load, _, .refl, .inr ⟨⟨rfl, rfl, rfl, top, by rv_writes kept with [put_apply, live]⟩,
        BitVec.add_comm ..⟩⟩
  obtain ⟨u, path, ⟨keep, count, site⟩ | ⟨call, target⟩⟩ := arrive
  · replace keep : Changes (spots sp [] ++ [T.epochRange]) t.mem u.mem := keep.parts fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨T.epochRange, by simp [spots], CacheTable.epoch_part h.world.layout lt⟩
    rcases site with ⟨site, more⟩ | site
    · exact .code path (next u more (h.next touched_moving site keep (by decide) (by simp)) count)
    · exact .code path (last u _ (h.next touched_moving site keep (by decide) (by simp)))
  refine .code path (h.world.marking srv (by decide) (by simp) call (by decide)
    (target ▸ CacheTable.mark_part h.world.layout lt) fun v site keep => ?_)
  have h2 := h.next touched_moving site keep (by decide) (by simp)
  have env2 := h2.env (h2.world.linked .epochCheck)
  have number := count h2.world.fields h2.world.layout
  have load2 := h2.world.load 232#64 4 (by decide) (by decide)
  have more : CheckedArrives p v (fun w =>
      (i + 1 < T.size ∧
        At p sp T I cell guard base r (live r T cell (word (i + 1)) 1 1) 138#64 w ∧
        w.regs 12 = word T.size) ∨
      At p sp T I cell guard base r (live r T cell (word (i + 1)) 1 1) 198#64 w) := by
    have point := h2.point
    have keepH := h2
    rv_tap_open point env2 v here coreRV64CuckooEpochCheck as q mem top kept change code ex
    replace number :
        ((readLE mem (T.place + 232#64) 4).truncate 32).signExtend 64 = word T.size := number
    have r8 : q 8 = word i := kept 8 (by decide)
    have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
    have first : q 9 + 24 = T.place + 232#64 := by rw [r9, BitVec.add_assoc]; rfl
    rv_window code ex
    simp only [first, number, r8, up, far, total, decide_eq_true_eq]
    refine ⟨load2, ?_⟩
    by_cases more : i + 1 < T.size
    · rw [ite_eq_left more]
      exact ⟨_, .refl, .inl ⟨more, { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }, rfl⟩⟩
    · rw [ite_eq_right more]
      exact ⟨_, .refl, .inr { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }⟩
  obtain ⟨w, path2, ⟨more, done, count⟩ | done⟩ := more
  · exact .code path2 (next w more done count)
  · exact .code path2 (last w _ done)

/-- The loop ends. -/
theorem sweepAll (srv : Serves lib p T I)
    (last : ∀ u x, At p sp T I cell guard base r (live r T cell x 1 1) 198#64 u →
      Served p lib post u) (n i : Nat) (left : i + (n + 1) = T.size)
    (h : At p sp T I cell guard base r (live r T cell (word i) 1 1) 140#64 t)
    (size : t.regs 12 = word T.size) (ages : t.regs 13 = T.epochs) : Served p lib post t := by
  induction n generalizing i t with
  | zero => exact sweepStep srv h size ages (by omega) (fun _ more => by omega) last
  | succ n ih =>
    refine sweepStep srv h size ages (by omega) (fun u _ go size => ?_) last
    obtain ⟨v, path, go, size, ages⟩ := sweepHead go size
    exact .code path (ih (i + 1) (by omega) go size ages)

end BtcLean.Impl.ISA.RV64.CacheAging
