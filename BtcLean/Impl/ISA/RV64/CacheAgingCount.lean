import BtcLean.Impl.ISA.Core.CacheIndex
import BtcLean.Impl.ISA.RV64.CacheAgingEnter

/-!
  # The first loop that ages Core's signature cache on RV64

  The loop counts the entries of the newer generation. The proof does not need
  the count, because every result leads to a table with the same entries.

  Checked claims:
  * The loop reads the ages and the marks of all entries. It ends and changes
    nothing.
-/

namespace BtcLean.Impl.ISA.RV64.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable)
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard x a b : Word}
  {base : Memory} {r : Nat → Word} {t : State} {i : Nat}

/-- The number of entries as the code reads it. -/
theorem count {m : Memory} (f : T.Fields m) (l : T.Layout) :
    ((readLE m (T.place + 232#64) 4).truncate 32).signExtend 64 = word T.size := by
  rw [f.sizeAt]
  exact Core.CacheIndex.index (by rw [Core.CacheIndex.value l.small]; exact l.small)

/-- The loop starts. -/
theorem countStart (h : At p sp T I cell guard base r (live r T cell x a b) 36#64 t)
    (object : t.regs 10 = T.place + 208#64) :
    CheckedArrives p t (fun u => At p sp T I cell guard base r (live r T cell x a b) 56#64 u ∧
      u.regs 14 = word 0 ∧ u.regs 12 = word T.size ∧ u.regs 13 = T.epochs) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have number := count h.world.fields h.world.layout
  have ages := h.world.fields.epochsAt
  have load := h.world.load 232#64 4 (by decide) (by decide)
  have load2 := h.world.load 248#64 8 (by decide) (by decide)
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  replace object : q 10 = T.place + 208#64 := object
  replace number :
      ((readLE mem (T.place + 232#64) 4).truncate 32).signExtend 64 = word T.size := number
  replace ages : readLE mem (T.place + 248#64) 8 = T.epochs := ages
  have first : q 10 + 24 = T.place + 232#64 := by rw [object, BitVec.add_assoc]; rfl
  have second : q 10 + 40 = T.place + 248#64 := by rw [object, BitVec.add_assoc]; rfl
  have many : word T.size ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [Core.CacheIndex.value small] at this
    exact absurd this (by simpa using pos.ne')
  rv_window code ex
  simp only [first, number, beq_iff_eq, many, ↓reduceIte]
  refine ⟨load, ?_⟩
  rv_window code ex
  simp only [second, ages]
  exact ⟨load2, _, .refl, { keepH with
    pc := rfl
    top := top
    live := by rv_writes kept with [put_apply, live] }, rfl, rfl, rfl⟩

/-- The loop looks at one entry. -/
theorem countStep (h : At p sp T I cell guard base r (live r T cell x a b) 56#64 t)
    (index : t.regs 14 = word i) (size : t.regs 12 = word T.size) (ages : t.regs 13 = T.epochs)
    (lt : i < T.size) :
    CheckedArrives p t (fun u =>
      (i + 1 < T.size ∧ At p sp T I cell guard base r (live r T cell x a b) 56#64 u ∧
        u.regs 14 = word (i + 1) ∧ u.regs 12 = word T.size ∧ u.regs 13 = T.epochs) ∨
      (At p sp T I cell guard base r (live r T cell x a b) 110#64 u ∧
        u.regs 12 = word T.size ∧ u.regs 13 = T.epochs)) := by
  have env := h.env (h.world.linked .epochCheck)
  have point := h.point
  have small := h.world.layout.small
  have marks := h.world.fields.marksAt
  have age := (h.world.epoch lt).1
  have mark := (h.world.mark lt).1
  have load := h.world.load 240#64 8 (by decide) (by decide)
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooEpochCheck as q mem top kept change code ex
  replace index : q 14 = word i := index
  replace size : q 12 = word T.size := size
  replace ages : q 13 = T.epochs := ages
  replace marks : readLE mem (T.place + 240#64) 8 = T.marks := marks
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  rv_window code ex
  have third : q 9 + 32 = T.place + 240#64 := by rw [r9, BitVec.add_assoc]; rfl
  have place : ((word i).truncate 32 >>> 6).signExtend 64 <<< 3 + T.epochs =
      T.epochs + word (8 * (i / 64)) := by
    rw [Core.CacheIndex.epoch (lt.trans small)]; exact BitVec.add_comm ..
  simp only [index, ages, place]
  refine ⟨age, ?_⟩
  generalize readLE mem (T.epochs + word (8 * (i / 64))) 8 = bits
  have up : ((word i + 1).truncate 32).signExtend 64 = word (i + 1) :=
    Core.CacheIndex.next (by omega)
  have far : (word (i + 1)).toNat = i + 1 := Core.CacheIndex.value (by omega)
  have last : (word T.size).toNat = T.size := Core.CacheIndex.value small
  split
  · rv_window code ex
    simp only [index, size, up, far, last, decide_eq_true_eq]
    by_cases more : i + 1 < T.size
    · rw [ite_eq_right (by omega)]
      exact ⟨_, .refl, .inl ⟨more, { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }, rfl, size, ages⟩⟩
    · rw [ite_eq_left (by omega)]
      exact ⟨_, .refl, .inr ⟨{ keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }, size, ages⟩⟩
  · rv_window code ex
    simp only [third, marks]
    refine ⟨load, ?_⟩
    simp only [index, size, up, far, last, decide_eq_true_eq,
      Core.CacheIndex.mark (lt.trans small)]
    refine ⟨mark, ?_⟩
    by_cases more : i + 1 < T.size
    · rw [ite_eq_left more]
      exact ⟨_, .refl, .inl ⟨more, { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }, rfl, size, ages⟩⟩
    · rw [ite_eq_right more]
      exact ⟨_, .refl, .inr ⟨{ keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, live] }, size, ages⟩⟩

/-- The loop ends. -/
theorem countAll (n i : Nat) (left : i + (n + 1) = T.size)
    (h : At p sp T I cell guard base r (live r T cell x a b) 56#64 t)
    (index : t.regs 14 = word i) (size : t.regs 12 = word T.size) (ages : t.regs 13 = T.epochs) :
    CheckedArrives p t (fun u => At p sp T I cell guard base r (live r T cell x a b) 110#64 u ∧
      u.regs 12 = word T.size ∧ u.regs 13 = T.epochs) := by
  induction n generalizing i t with
  | zero =>
    obtain ⟨u, path, ⟨more, -⟩ | done⟩ := countStep h index size ages (by omega)
    · omega
    · exact ⟨u, path, done⟩
  | succ n ih =>
    obtain ⟨u, path, ⟨more, go, index, size, ages⟩ | done⟩ :=
      countStep h index size ages (by omega)
    · obtain ⟨v, rest, done⟩ := ih (i + 1) (by omega) go index size ages
      exact ⟨v, path.trans rest, done⟩
    · exact ⟨u, path, done⟩

end BtcLean.Impl.ISA.RV64.CacheAging
