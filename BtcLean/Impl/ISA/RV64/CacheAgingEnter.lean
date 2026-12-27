import BtcLean.Impl.ISA.RV64.CacheBody
import BtcLean.Impl.ISA.RV64.CacheCalls
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The entry of the code that ages Core's signature cache on RV64

  Core's cuckoo table counts new entries. When the counter reaches zero, a
  function marks the entries of the older generation as free. This module has
  the prologue of that function.

  Checked claims:
  * The prologue saves the registers and the stack guard and reads the counter.
-/

namespace BtcLean.Impl.ISA.RV64.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CacheTables
open Core (CacheImports CacheTable)
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (Foreign spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreRV64CuckooEpochCheckBase

/-- The function with its 64-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64CuckooEpochCheck
  size := 4160

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(56#64, 1), (48#64, 8), (40#64, 9), (32#64, 18), (24#64, 19), (16#64, 20)]

/-- The slot of the stack guard. -/
abbrev own : Word := 8#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word} {m : Memory}
  {r : Nat → Word}

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 48#64) (r 8)
  let m := storeLE 8 m (sp + 32#64) (r 18)
  let m := storeLE 8 m (sp + 40#64) (r 9)
  let m := storeLE 8 m (sp + 56#64) (r 1)
  let m := storeLE 8 m (sp + 24#64) (r 19)
  let m := storeLE 8 m (sp + 16#64) (r 20)
  storeLE 8 m (sp + 8#64) guard

/-- The live registers. S0 is the counter or the index of an entry, S1 the
table, S2 the address of the guard. S3 and S4 change in front of the second
loop. -/
def live (g : Nat → Word) (T : CacheTable) (cell x a b : Word) : Nat → Word :=
  fun j => if j = 8 then x else if j = 9 then T.place + 208#64 else if j = 18 then cell
    else if j = 19 then a else if j = 20 then b else g j

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(8#64, 56)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(8#64, 56)]) a b) (o v : Word)
      (fit : (o - 8#64).toNat + 8 ≤ 56) :
      Changes (spots sp [(8#64, 56)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (8#64, 56)) (by simp) fit b v)
  unfold framed
  iterate 7
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, Scan.read_eight,
      DisjointRead.read_field, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, Scan.read_eight]

/-- The prologue. The code goes on in one of two places, which depends on the
counter. -/
theorem enter (w : World p routine.zone sp T I cell guard m) (top : r 2 = sp + 64#64)
    (place : r 10 = T.place + 208#64) :
    CheckedArrives p ⟨here, r, m⟩ (fun t => ∃ c,
      (c ≠ 0 ∧ Point routine sp (framed m sp guard r) [] (live r T cell c (r 19) (r 20)) 252#64 t) ∨
      (t.regs 10 = T.place + 208#64 ∧
        Point routine sp (framed m sp guard r) [] (live r T cell 0 (r 19) (r 20)) 36#64 t)) := by
  have env : Env routine p sp m := by
    simpa using w.env (Q := routine) (d := 0) (w.linked .epochCheck) (by decide) (by decide)
  have code : Mapped here coreRV64CuckooEpochCheck m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  have got : Foreign routine p sp (here + 10534778#64) 8 := w.guardSlot.area
  have link : readLE m (here + 10534778#64) 8 = cell := w.guardSlot.at_
  have live := w.guardCell.area
  have value := w.guardCell.at_
  have count := w.load 288#64 4 (by decide) (by decide)
  have countAway : Foreign routine p sp (T.place + 288#64) 4 :=
    ⟨(w.object 288#64 4 (by decide)).1, (w.object 288#64 4 (by decide)).2.2⟩
  rv_window code ex
  rv_tap_put env code ex here coreRV64CuckooEpochCheck with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have counter : r 10 + 80 = T.place + 288#64 := by rw [place, BitVec.add_assoc]; rfl
  simp (disch := decide) only [counter, skip countAway]
  generalize BitVec.signExtend 64 (BitVec.truncate 32 (readLE m (T.place + 288#64) 4)) = c
  refine ⟨count, ?_⟩
  iterate 1 rv_tap_put env code ex here coreRV64CuckooEpochCheck with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  iterate 4 rv_tap_put env code ex here coreRV64CuckooEpochCheck with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip live, value]
  refine ⟨⟨w.round, live.1⟩, ?_⟩
  rv_tap_put env code ex here coreRV64CuckooEpochCheck with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  by_cases zero : c = 0
  · simp only [bne_iff_ne, ne_eq, zero, not_true_eq_false, ↓reduceIte]
    refine ⟨_, .refl, 0, .inr ⟨place, rfl, shape, saved_all.mpr ?_, .refl⟩⟩
    refine ⟨rfl, rfl, rfl, place, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, ↓reduceIte]
    refine ⟨_, .refl, c, .inl ⟨zero, rfl, shape, saved_all.mpr ?_, .refl⟩⟩
    refine ⟨rfl, rfl, rfl, place, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The parts of the function. -/
abbrev frame : Frame where
  routine := routine
  table := table
  own := own
  zone := routine.zone
  free := [low]

/-- The ranges that the function changes. -/
abbrev touched (T : CacheTable) : List (Word × Nat) := [T.counter, T.markRange, T.epochRange]

/-- They belong to the ranges that a new entry may change. -/
theorem touched_moving : ∀ x ∈ touched T, x ∈ T.moving := by
  simp [touched, CacheTable.moving]

/-- The facts at a point of the function. -/
abbrev At (p : Permissions) (sp : Word) (T : CacheTable) (I : CacheImports) (cell guard : Word) :=
  Body frame p sp T I cell guard (touched T)

end BtcLean.Impl.ISA.RV64.CacheAging
