import BtcLean.Impl.ISA.RV64.CacheArrive
import BtcLean.Impl.ISA.RV64.CacheBody
import BtcLean.Impl.ISA.RV64.CacheCalls
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept

/-!
  # The entry of the insertion into Core's signature cache on RV64

  This is the prologue of the insertion into Core's cuckoo table. The caller
  has the new entry at its stack pointer.

  Checked claims:
  * The prologue saves the registers and the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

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
abbrev here : Word := coreRV64CuckooInsertBase

/-- The function with its 320-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64CuckooInsert
  size := 4416

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(312#64, 1), (304#64, 8), (296#64, 9), (288#64, 18), (280#64, 19), (272#64, 20), (264#64, 21),
    (256#64, 22), (248#64, 23), (240#64, 24), (232#64, 25), (224#64, 26), (216#64, 27)]

/-- The slot of the stack guard. -/
abbrev own : Word := 200#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word} {m : Memory}
  {r : Nat → Word}

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 272#64) (r 20)
  let m := storeLE 8 m (sp + 200#64) guard
  let m := storeLE 8 m (sp + 304#64) (r 8)
  let m := storeLE 8 m (sp + 296#64) (r 9)
  let m := storeLE 8 m (sp + 288#64) (r 18)
  let m := storeLE 8 m (sp + 264#64) (r 21)
  let m := storeLE 8 m (sp + 256#64) (r 22)
  let m := storeLE 8 m (sp + 240#64) (r 24)
  let m := storeLE 8 m (sp + 216#64) (r 27)
  let m := storeLE 8 m (sp + 312#64) (r 1)
  let m := storeLE 8 m (sp + 280#64) (r 19)
  let m := storeLE 8 m (sp + 248#64) (r 23)
  let m := storeLE 8 m (sp + 232#64) (r 25)
  storeLE 8 m (sp + 224#64) (r 26)

/-- The live registers. S0 is the new entry, S1 the table and S4 the address
of the guard. The others are temporary and have the values of `f`. -/
def live (r f : Nat → Word) (T : CacheTable) (sp cell : Word) : Nat → Word :=
  fun j => if j = 3 then r 3 else if j = 4 then r 4 else if j = 8 then sp + 320#64
    else if j = 9 then T.place + 208#64 else if j = 20 then cell else f j

/-- Any register file with these values fits. -/
theorem live_self {T : CacheTable} {sp cell : Word} {r s : Nat → Word} (gp : s 3 = r 3)
    (tp : s 4 = r 4) (entry : s 8 = sp + 320#64) (table : s 9 = T.place + 208#64)
    (guard : s 20 = cell) : ∀ j ∈ saved, s j = live r s T sp cell j :=
  saved_all.mpr ⟨gp, tp, entry, table, rfl, rfl, guard, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(200#64, 120)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(200#64, 120)]) a b) (o v : Word)
      (fit : (o - 200#64).toNat + 8 ≤ 120) :
      Changes (spots sp [(200#64, 120)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (200#64, 120)) (by simp) fit b v)
  unfold framed
  iterate 14
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, Scan.read_eight,
      DisjointRead.read_field, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, Scan.read_eight, DisjointRead.read_field]

/-- The parts of the function. The stack block includes the entry. -/
abbrev frame : Frame where
  routine := routine
  table := table
  own := own
  zone := (18446744073709547456#64, 4512)
  free := [(18446744073709547456#64, 4360), (320#64, 32)]

/-- The facts at a point of the function. -/
abbrev At (p : Permissions) (sp : Word) (T : CacheTable) (I : CacheImports) (cell guard : Word) :=
  Body frame p sp T I cell guard T.moving

/-- The prologue. -/
theorem enter (w : World p frame.zone sp T I cell guard m) (top : r 2 = sp + 320#64)
    (place : r 10 = T.place + 208#64) (entry : r 11 = sp + 320#64) :
    CheckedArrives p ⟨here, r, m⟩ (fun t => t.regs 10 = T.place + 208#64 ∧
      Point routine sp (framed m sp guard r) [] (live r r T sp cell) 48#64 t) := by
  have env : Env routine p sp m := by
    simpa using w.env (Q := routine) (d := 0) (w.linked .insert) (by decide) (by decide)
  have code : Mapped here coreRV64CuckooInsert m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  have wide : StackBlock.Nested frame.zone routine.zone 0#64 := by decide
  have near {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable frame.zone sp a n) :
      Foreign routine p sp a n := by
    have := h.nested wide
    rwa [BitVec.add_zero] at this
  have got : Foreign routine p sp (here + 10534504#64) 8 := near w.guardSlot.area
  have link : readLE m (here + 10534504#64) 8 = cell := w.guardSlot.at_
  have live : Foreign routine p sp cell 8 := near w.guardCell.area
  have value := w.guardCell.at_
  rv_window code ex
  rv_tap_put env code ex here coreRV64CuckooInsert with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link, skip live, value]
  refine ⟨⟨by decide, got.1⟩, ⟨w.round, live.1⟩, ?_⟩
  iterate 12 rv_tap_put env code ex here coreRV64CuckooInsert with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine Env.put env code (by decide) fun code => ?_
  refine ⟨_, .refl, place, rfl, shape, saved_all.mpr ?_, .refl⟩
  exact ⟨rfl, rfl, entry, place, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
