import BtcLean.Impl.ISA.RV64.CacheBody
import BtcLean.Impl.ISA.RV64.CacheCalls
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The entry to a lookup in Core's signature cache on RV64

  SignatureCache::Get saves the registers and the stack guard and takes the
  shared lock of the cache. A program without threads skips the lock.

  Checked claims:
  * The prologue stores the registers and the guard in fixed slots.
  * The lock succeeds, and the code goes on with the same live registers.
-/

namespace BtcLean.Impl.ISA.RV64.CacheLookup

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
abbrev here : Word := coreRV64SignatureCacheGetBase

/-- The function with its 176-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64SignatureCacheGet
  size := 4272

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(168#64, 1), (160#64, 8), (152#64, 9), (144#64, 18), (136#64, 19), (128#64, 20), (120#64, 21),
    (112#64, 22), (104#64, 23), (96#64, 24), (88#64, 25)]

/-- The slot of the stack guard. -/
abbrev own : Word := 72#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word} {m : Memory}
  {r g : Nat → Word} {t : State}


/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 112#64) (r 22)
  let m := storeLE 8 m (sp + 160#64) (r 8)
  let m := storeLE 8 m (sp + 152#64) (r 9)
  let m := storeLE 8 m (sp + 144#64) (r 18)
  let m := storeLE 8 m (sp + 136#64) (r 19)
  let m := storeLE 8 m (sp + 128#64) (r 20)
  let m := storeLE 8 m (sp + 120#64) (r 21)
  let m := storeLE 8 m (sp + 104#64) (r 23)
  let m := storeLE 8 m (sp + 168#64) (r 1)
  let m := storeLE 8 m (sp + 96#64) (r 24)
  let m := storeLE 8 m (sp + 88#64) (r 25)
  storeLE 8 m (sp + 72#64) guard

/-- The live registers after the prologue. S0 is the entry, S1 the result of a
lock that must be tried again, S2 the lock function, S3 tells whether the
program has threads, S4 is the lock, S5 the cache, S6 the address of the guard
and S7 asks for the mark. -/
def live (g : Nat → Word) (T : CacheTable) (I : CacheImports) (cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 11 else if j = 9 then 11 else if j = 18 then I.read
    else if j = 19 then I.threads else if j = 20 then T.place + 304#64 else if j = 21 then T.place
    else if j = 22 then cell else if j = 23 then g 12 else g j

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(72#64, 104)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(72#64, 104)]) a b) (o v : Word)
      (fit : (o - 72#64).toNat + 8 ≤ 104) :
      Changes (spots sp [(72#64, 104)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (72#64, 104)) (by simp) fit b v)
  unfold framed
  iterate 12
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, Scan.read_eight,
      DisjointRead.read_field, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, Scan.read_eight]

/-- The prologue. -/
theorem enter (w : World p routine.zone sp T I cell guard m) (top : r 2 = sp + 176#64)
    (place : r 10 = T.place) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      (I.threads = 0 ∧ Point routine sp (framed m sp guard r) [] (live r T I cell) 96#64 t) ∨
      (I.threads ≠ 0 ∧
        Point routine sp (framed m sp guard r) [] (live r T I cell) 72#64 t)) := by
  have env : Env routine p sp m := by
    simpa using w.env (Q := routine) (d := 0) (w.linked .get) (by decide) (by decide)
  have code : Mapped here coreRV64SignatureCacheGet m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  have got : Foreign routine p sp (here + 10010874#64) 8 := w.guardSlot.area
  have link : readLE m (here + 10010874#64) 8 = cell := w.guardSlot.at_
  have live := w.guardCell.area
  have value := w.guardCell.at_
  have reads : Foreign routine p sp (here + 10017690#64) 8 := w.readSlot.area
  have readAt : readLE m (here + 10017690#64) 8 = I.read := w.readSlot.at_
  have threads : Foreign routine p sp (here + 10019618#64) 8 := w.threadSlot.area
  have threadAt : readLE m (here + 10019618#64) 8 = I.threads := w.threadSlot.at_
  rv_window code ex
  rv_tap_put env code ex here coreRV64SignatureCacheGet with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  iterate 10 rv_tap_put env code ex here coreRV64SignatureCacheGet with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip live, value]
  refine ⟨⟨w.round, live.1⟩, ?_⟩
  rv_tap_put env code ex here coreRV64SignatureCacheGet with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip reads, readAt, skip threads, threadAt, place]
  refine ⟨⟨by decide, threads.1⟩, ⟨by decide, reads.1⟩, ?_⟩
  by_cases none : I.threads = 0
  · simp (config := { decide := true }) only [none, ↓reduceIte]
    refine ⟨_, .refl, .inl ⟨trivial, rfl, shape, saved_all.mpr ?_, .refl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, none.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [beq_iff_eq, none, ↓reduceIte]
    refine ⟨_, .refl, .inr ⟨none, rfl, shape, saved_all.mpr ?_, .refl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The parts of the function. -/
abbrev frame : Frame where
  routine := routine
  table := table
  own := own
  zone := routine.zone
  free := [(18446744073709547520#64, 4168)]

/-- The facts at a point of the function. -/
abbrev At (p : Permissions) (sp : Word) (T : CacheTable) (I : CacheImports) (cell guard : Word) :=
  Body frame p sp T I cell guard T.quiet

variable {base : Memory} {lib : Library} {post : State → Prop}

/-- A lookup changes only ranges of the table that a new entry may change. -/
theorem quiet_moving : ∀ x ∈ T.quiet, x ∈ T.moving := by
  simp [CacheTable.quiet, CacheTable.moving]

/-- The function takes the lock. -/
theorem lock (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (live r T I cell) 72#64 t)
    (next : ∀ u, At p sp T I cell guard base r (live r T I cell) 96#64 u → Served p lib post u) :
    Served p lib post t := by
  have env := h.env (h.world.linked .get)
  have arrive : CheckedArrives p t (fun u =>
      Calling sp (live r T I cell) t.mem I.read (here + 76#64) u ∧ u.regs 10 = T.lock.1) := by
    have point := h.point
    have even := h.world.even.1
    rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
    have r18 : q 18 = I.read := kept 18 (by decide)
    have r20 : q 20 = T.place + 304#64 := kept 20 (by decide)
    rv_window code ex
    exact ⟨_, .refl, ⟨by rw [r18]; exact even, rfl, rfl, top, by rv_saved kept⟩, r20⟩
  obtain ⟨u, path, call, a0⟩ := arrive
  refine .code path (h.world.locking srv (by decide) (.inl rfl) call (by decide) a0
    fun v site keep zero => ?_)
  have h2 := h.next quiet_moving site keep (by decide) (by simp)
  have env2 := h2.env (h2.world.linked .get)
  have more : CheckedArrives p v (fun w => At p sp T I cell guard base r (live r T I cell) 96#64 w)
      := by
    have point := h2.point
    have keepH := h2
    rv_tap_open point env2 v here coreRV64SignatureCacheGet as q mem top kept change code ex
    replace zero : q 10 = 0 := zero
    have r9 : q 9 = 11 := kept 9 (by decide)
    rv_window code ex
    simp (config := { decide := true }) only [zero, r9, ↓reduceIte]
    rv_window code ex
    simp (config := { decide := true }) only [zero, ↓reduceIte]
    exact ⟨_, .refl, { keepH with pc := rfl, top := top, live := by rv_saved kept }⟩
  obtain ⟨w, path2, done⟩ := more
  exact .code path2 (next w done)

end BtcLean.Impl.ISA.RV64.CacheLookup
