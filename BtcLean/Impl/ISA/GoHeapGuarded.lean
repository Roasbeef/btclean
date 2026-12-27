import BtcLean.Impl.ISA.GoGift
import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.GoSink

/-!
  # A heap with room only while the assertion cache is valid

  The proofs about the opcodes need a valid assertion cache in every memory that
  has room for one opcode. Not every memory with room has one. This module
  changes the view of the heap: a memory without a valid cache has no room.

  Every contract of a library call says that the cache stays valid. So the
  contracts for the old view give the contracts for the new one, for every heap
  and for every library.

  Checked claims:
  * Every memory with room has a valid cache.
  * Both views agree on a memory with a valid cache.
  * An effect on the old view is an effect on the new one.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g o sp src x : Word}
  {I : Word → Prop} {start m heap : Memory} {rs : List (Word × Nat)} {msg : List UInt8}
  {cost n : Nat}

namespace GoHeap

open Classical in
/-- The view of the heap that has room only while the assertion cache is
valid. -/
noncomputable def guarded (H : GoHeap) (C : GoAssert) (p : Permissions) : GoHeap where
  records := H.records
  live := H.live
  room m := if C.Cached p H m then H.room m else 0
  charge := H.charge
  floor := H.floor
  marks := H.marks
  routine := H.routine
  self := H.self
  nil := H.nil
  view m heap same := by
    refine ⟨(H.view m heap same).1, ?_⟩
    have valid : C.Cached p H heap ↔ C.Cached p H m :=
      ⟨fun h => h.same fun x mine => (same x mine).symm, fun h => h.same same⟩
    simp only [valid, (H.view m heap same).2]

/-- A memory with a valid cache has the same room in both views. -/
theorem guarded_room (h : C.Cached p H m) : (H.guarded C p).room m = H.room m := by
  simp only [guarded, h, ite_true]

open Classical in
/-- The new view never has more room. -/
theorem guarded_le : (H.guarded C p).room m ≤ H.room m := by
  change (if _ then _ else _) ≤ _
  split
  · exact le_rfl
  · exact Nat.zero_le _

private theorem guarded_probe {b j : Word} : ∀ {n : Nat} {t : Word},
    C.Probe p (H.guarded C p) m b j n t ↔ C.Probe p H m b j n t
  | 0, _ => Iff.rfl
  | _ + 1, _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl guarded_probe))

/-- Both views agree on valid caches. -/
theorem guarded_iff : C.Cached p (H.guarded C p) m ↔ C.Cached p H m :=
  forall_congr' fun _ => forall_congr' fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun _ => guarded_probe))

/-- Every memory with room has a valid cache. -/
theorem guarded_cached (room : 0 < (H.guarded C p).room m) :
    C.Cached p (H.guarded C p) m := by
  rw [guarded_iff]
  by_contra no
  have none : (H.guarded C p).room m = 0 := ite_eq_right no
  omega

/-- Both views leave the same bytes alone. -/
theorem guarded_safe : (H.guarded C p).Safe = H.Safe := by
  funext sp m x
  exact propext ⟨fun h => ⟨h.live, h.user, h.high⟩, fun h => ⟨h.live, h.user, h.high⟩⟩

/-- A smaller room after some steps. -/
theorem guarded_drop (h : H.room m ≤ H.room heap + cost)
    (valid : C.Cached p H m → C.Cached p H heap) :
    (H.guarded C p).room m ≤ (H.guarded C p).room heap + cost := by
  by_cases yes : C.Cached p H m
  · rwa [guarded_room yes, guarded_room (valid yes)]
  · have none : (H.guarded C p).room m = 0 := ite_eq_right yes
    omega

end GoHeap

open GoHeap

/-- Both views have the same slices. -/
theorem guarded_source : Source p (H.guarded C p) a m src n = Source p H a m src n := by
  unfold Source
  rw [guarded_safe]

/-- Both views let a routine read the same bytes. -/
theorem guarded_reads : Reads p (H.guarded C p) a m = Reads p H a m := by
  funext x
  unfold Reads
  rw [guarded_safe]

/-- A frame of the new view is a frame of the old one. -/
theorem GoFrame.unguard (h : GoFrame p (H.guarded C p) a g I start m) :
    GoFrame p H a g I start m where
  held := ⟨h.held.deep, h.held.write, h.held.read, h.held.records⟩
  aligned := h.aligned
  used := ⟨guarded_safe (H := H) ▸ h.used.area, h.used.whole⟩
  guard := h.guard
  bound := h.bound
  mark := h.mark
  off := h.off
  same := h.same
  safe x mem := guarded_safe (H := H) ▸ h.safe x mem

/-- A frame of the old view is a frame of the new one. -/
theorem GoFrame.guarded (h : GoFrame p H a g I start m) :
    GoFrame p (H.guarded C p) a g I start m where
  held := ⟨h.held.deep, h.held.write, h.held.read, h.held.records⟩
  aligned := h.aligned
  used := ⟨guarded_safe (H := H) ▸ h.used.area, h.used.whole⟩
  guard := h.guard
  bound := h.bound
  mark := h.mark
  off := h.off
  same := h.same
  safe x mem := guarded_safe (H := H) ▸ h.safe x mem

/-- An object of the new view is an object of the old one. -/
theorem GoOwned.unguard (h : GoOwned p (H.guarded C p) a I o n m) : GoOwned p H a I o n m :=
  ⟨h.read, h.write, guarded_safe (H := H) ▸ h.safe, h.off, h.apart⟩

/-- An object of the old view is an object of the new one. -/
theorem GoOwned.guarded (h : GoOwned p H a I o n m) : GoOwned p (H.guarded C p) a I o n m :=
  ⟨h.read, h.write, guarded_safe (H := H) ▸ h.safe, h.off, h.apart⟩

/-- A digest of the new view is a digest of the old one. -/
theorem GoSink.unguard (h : GoSink p (H.guarded C p) a I o msg m) : GoSink p H a I o msg m :=
  ⟨h.toGoOwned.unguard, h.aligned, h.stream⟩

/-- An effect on the old view is an effect on the new one. -/
theorem GoEffect.guarded (h : GoEffect p C H sp rs cost m heap) :
    GoEffect p C (H.guarded C p) sp rs cost m heap where
  grown := ⟨h.grown.live, guarded_drop h.grown.room h.cached⟩
  kept x safe := h.kept x (guarded_safe (H := H) ▸ safe)
  tables := h.tables
  cached c := guarded_iff.mpr (h.cached (guarded_iff.mp c))

/-- A call that takes an object in the old view takes it in the new one. -/
theorem GoGift.guarded (h : GoGift p C H sp o n rs cost m heap) :
    GoGift p C (H.guarded C p) sp o n rs cost m heap where
  live := h.live
  room := guarded_drop h.room h.cached
  kept x safe := h.kept x (guarded_safe (H := H) ▸ safe)
  tables := h.tables
  cached c := guarded_iff.mpr (h.cached (guarded_iff.mp c))

end BtcLean.Impl.ISA
