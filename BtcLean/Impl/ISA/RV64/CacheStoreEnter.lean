import BtcLean.Impl.ISA.RV64.CacheArrive
import BtcLean.Impl.ISA.RV64.CacheBody
import BtcLean.Impl.ISA.RV64.CacheCalls
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The entry of SignatureCache::Set on RV64

  The function takes the lock, copies the entry to its frame and inserts it.
  This module has the prologue and the lock.

  Checked claims:
  * The prologue saves the registers and the stack guard.
  * The function takes the lock.
-/

namespace BtcLean.Impl.ISA.RV64.CacheStore

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CacheTables
open Core (CacheImports CacheTable)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (saved_all aligned_add)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreRV64SignatureCacheSetBase

/-- The function with its 96-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64SignatureCacheSet
  size := 4192

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(88#64, 1), (80#64, 8), (72#64, 9), (64#64, 18), (56#64, 19), (48#64, 20)]

/-- The slot of the stack guard. -/
abbrev own : Word := 40#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word} {m : Memory}
  {r g : Nat → Word} {t : State}

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 72#64) (r 9)
  let m := storeLE 8 m (sp + 80#64) (r 8)
  let m := storeLE 8 m (sp + 64#64) (r 18)
  let m := storeLE 8 m (sp + 56#64) (r 19)
  let m := storeLE 8 m (sp + 48#64) (r 20)
  let m := storeLE 8 m (sp + 88#64) (r 1)
  storeLE 8 m (sp + 40#64) guard

/-- The live registers after the prologue. S0 is the cache, S1 the address of
the guard, S2 tells whether the program has threads, S3 is the lock and S4 the
entry. -/
def live (g : Nat → Word) (T : CacheTable) (I : CacheImports) (cell : Word) : Nat → Word :=
  fun j => if j = 8 then T.place else if j = 9 then cell else if j = 18 then I.threads
    else if j = 19 then T.place + 304#64 else if j = 20 then g 11 else g j

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(40#64, 56)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(40#64, 56)]) a b) (o v : Word)
      (fit : (o - 40#64).toNat + 8 ≤ 56) :
      Changes (spots sp [(40#64, 56)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (40#64, 56)) (by simp) fit b v)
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

/-- The parts of the function. The stack block has room for the insertion. -/
abbrev frame : Frame where
  routine := routine
  table := table
  own := own
  zone := (18446744073709547136#64, 4576)
  free := [(18446744073709547136#64, 4512)]

/-- The facts at a point of the function. -/
abbrev At (p : Permissions) (sp : Word) (T : CacheTable) (I : CacheImports) (cell guard : Word) :=
  Body frame p sp T I cell guard T.moving

/-- The prologue. -/
theorem enter (w : World p frame.zone sp T I cell guard m) (top : r 2 = sp + 96#64)
    (place : r 10 = T.place) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      (I.threads = 0 ∧ Point routine sp (framed m sp guard r) [] (live r T I cell) 68#64 t) ∨
      (I.threads ≠ 0 ∧
        Point routine sp (framed m sp guard r) [] (live r T I cell) 48#64 t)) := by
  have env : Env routine p sp m := by
    simpa using w.env (Q := routine) (d := 0) (w.linked .set) (by decide) (by decide)
  have code : Mapped here coreRV64SignatureCacheSet m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  have wide : StackBlock.Nested frame.zone routine.zone 0#64 := by decide
  have near {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable frame.zone sp a n) :
      Foreign routine p sp a n := by
    have := h.nested wide
    rwa [BitVec.add_zero] at this
  have got : Foreign routine p sp (here + 10010262#64) 8 := near w.guardSlot.area
  have link : readLE m (here + 10010262#64) 8 = cell := w.guardSlot.at_
  have live := near w.guardCell.area
  have value := w.guardCell.at_
  have threads : Foreign routine p sp (here + 10019006#64) 8 := near w.threadSlot.area
  have threadAt : readLE m (here + 10019006#64) 8 = I.threads := w.threadSlot.at_
  rv_window code ex
  rv_tap_put env code ex here coreRV64SignatureCacheSet with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  iterate 5 rv_tap_put env code ex here coreRV64SignatureCacheSet with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip live, value]
  refine ⟨⟨w.round, live.1⟩, ?_⟩
  rv_tap_put env code ex here coreRV64SignatureCacheSet with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip threads, threadAt, place]
  refine ⟨⟨by decide, threads.1⟩, ?_⟩
  by_cases none : I.threads = 0
  · simp (config := { decide := true }) only [none, ↓reduceIte]
    refine ⟨_, .refl, .inl ⟨trivial, rfl, shape, saved_all.mpr ?_, .refl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, none.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [beq_iff_eq, none, ↓reduceIte]
    refine ⟨_, .refl, .inr ⟨none, rfl, shape, saved_all.mpr ?_, .refl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {base : Memory} {lib : Library} {post : State → Prop}

/-- The function takes the lock. -/
theorem lock (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (live r T I cell) 48#64 t)
    (next : ∀ u, At p sp T I cell guard base r (live r T I cell) 68#64 u →
      Changes (spots sp [low] ++ [T.lock]) t.mem u.mem → Served p lib post u) :
    Served p lib post t := by
  have env := h.env (h.world.linked .set)
  have even := h.world.even.2.1
  have slot := h.world.writeSlot
  have arrive : CheckedArrives p t (fun u =>
      Calling sp (live r T I cell) t.mem I.write (here + 60#64) u ∧ u.regs 10 = T.lock.1) := by
    have point := h.point
    rv_tap_open point env t here coreRV64SignatureCacheSet as q mem top kept change code ex
    have r19 : q 19 = T.place + 304#64 := kept 19 (by decide)
    have load : DataAccess p.readable (here + 10015286#64) 8 := ⟨by decide, slot.area.1⟩
    have value : readLE mem (here + 10015286#64) 8 = I.write := slot.at_
    rv_window code ex
    simp only [r19, value]
    exact ⟨load, _, .refl, ⟨even, rfl, rfl, top, by rv_saved kept⟩, rfl⟩
  obtain ⟨u, path, call, a0⟩ := arrive
  refine .code path (h.world.locking srv (by decide) (.inr (.inl rfl)) call (by decide) a0
    fun v site keep zero => ?_)
  have h2 := h.next (fun _ mem => mem) site keep (by decide) (by simp [CacheTable.moving])
  have env2 := h2.env (h2.world.linked .set)
  have more : CheckedArrives p v (fun w => w.mem = v.mem ∧
      At p sp T I cell guard base r (live r T I cell) 68#64 w) := by
    have point := h2.point
    have keepH := h2
    rv_tap_open point env2 v here coreRV64SignatureCacheSet as q mem top kept change code ex
    replace zero : q 10 = 0 := zero
    rv_block code 68
    simp (config := { decide := true }) only [zero, ↓reduceIte]
    exact ⟨_, .refl, rfl, { keepH with pc := rfl, top := top, live := by rv_saved kept }⟩
  obtain ⟨w, path2, mem, done⟩ := more
  exact .code path2 (next w done (mem ▸ keep))

end BtcLean.Impl.ISA.RV64.CacheStore
