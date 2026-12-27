import BtcLean.Impl.ISA.RV64.Chain.Connect.Places
import BtcLean.Impl.ISA.RV64.Chain.SinceGone

/-!
# The blocks that `ConnectBlock` has returned

At its end the function returns its blocks one after the other. The proof keeps the list of the
returned blocks. All other bytes in use have their old values, apart from those that the calls use
on the stack.

Checked claims:

* `Freed.slot`: a part of the frame keeps its value.
* `Freed.freed`: the state after one more returned block.
* `Freed.same_blocks`: the order of the returned blocks has no meaning.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {r : Nat → Word} {m heap out : Memory}
  {gone : List (Word × Nat)} {d : Word} {n : Nat}

/-- The stack of the functions that return the blocks. -/
abbrev cleanStack (r : Nat → Word) : Word × Nat := (r 2 - 7296#64, 4176)

/-- The function has returned the blocks `gone` since the memory was `m`. -/
structure Freed (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (gone : List (Word × Nat))
    (heap : Memory) : Prop where
  /-- The step. -/
  since : Since H gone [cleanStack r] 0 m heap
  /-- The returned blocks are not on the stack. -/
  away : ∀ g ∈ gone, Apart g (connectStack r)
  /-- They are not empty. -/
  sizes : ∀ g ∈ gone, 0 < g.2
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap

/-- Nothing has been returned. -/
theorem Freed.start : Freed H r m [] m :=
  ⟨Since.refl.wide fun _ mem => mem, by simp, by simp, .refl⟩

/-- A part of the frame above the stack of the calls keeps its value. -/
theorem Freed.slot (h : Freed H r m gone heap) {z : Word × Nat}
    (own : H.Owned m (r 2 - 1051696#64) 1051696) (part : Part z (connectStack r))
    (above : Apart (cleanStack r) z) : Copy m heap z.1 z.1 z.2 :=
  h.since.kept (taken_part own part) (fun g mem => (h.away g mem).mono_right part)
    (by simpa using above)

/-- The state after one more returned block. -/
theorem Freed.freed (h : Freed H r m gone heap)
    (release : H.Release [(r 2 - 7216#64, 4096)] heap out d n) (still : Frozen p heap out)
    (off : Apart (d, n) (connectStack r)) (some : 0 < n) : Freed H r m (gone ++ [(d, n)]) out :=
  ⟨h.since.returned release (S := [cleanStack r]) (by simpa using by region),
    List.forall_mem_append.mpr ⟨h.away, by simpa using off⟩,
    List.forall_mem_append.mpr ⟨h.sizes, by simpa using some⟩, h.same.trans still⟩

/-- The order of the returned blocks has no meaning. -/
theorem Freed.same_blocks {back : List (Word × Nat)} (h : Freed H r m gone heap)
    (same : ∀ g, g ∈ gone ↔ g ∈ back) : Freed H r m back heap :=
  ⟨h.since.wide fun g mem => (same g).mp mem, fun g mem => h.away g ((same g).mpr mem),
    fun g mem => h.sizes g ((same g).mpr mem), h.same⟩

end BtcLean.Impl.ISA.RV64.Chain
