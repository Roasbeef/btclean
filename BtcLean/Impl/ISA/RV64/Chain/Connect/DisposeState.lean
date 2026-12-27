import BtcLean.Impl.ISA.BlockImages.CoreLinksRV64
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptRow
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls

/-!
# The state of the destructor for the undo data

`ConnectBlock` calls it at its end. It returns the block of each script, the block of the coins of
each transaction, and the block of the vector.

Checked claims:

* `DisposeState.next`: the state at the next entry.
* `DisposeState.freed`: the state after one more returned block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u w : Nat → Word}
  {cell a d : Word} {count i n : Nat} {gone : List (Word × Nat)} {m heap out : Memory}

/-- The stack of the destructor and of the functions that it calls. -/
abbrev disposeStack (r : Nat → Word) : Word × Nat := (r 2 - 4176#64, 4176)

/-- The destructor has returned the blocks `gone` since the memory was `m`. It is at the entry `i`
of the vector at `a`, which has `count` entries. -/
structure DisposeState (p : Permissions) (H : Heap (Data p)) (cell : Word) (r : Nat → Word)
    (a : Word) (count : Nat) (m : Memory) (gone : List (Word × Nat)) (i : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The size of a script without a block. -/
  u18 : 0 < count → u 18 = 28#64
  /-- The entry. -/
  u19 : u 19 = a + BitVec.ofNat 64 (24 * i)
  /-- The end of the vector. -/
  u20 : u 20 = a + BitVec.ofNat 64 (24 * count)
  /-- The vector object. -/
  u21 : u 21 = r 10
  /-- The guard. -/
  u22 : u 22 = cell
  /-- The other registers. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 72#64) 8 = readLE heap cell 8
  /-- The returned blocks. -/
  since : Since H gone [disposeStack r] 0 m heap
  /-- They are apart from the stack. -/
  away : ∀ g ∈ gone, Apart g (disposeStack r)
  /-- They are not empty. -/
  sizes : ∀ g ∈ gone, 0 < g.2
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap

/-- The state after code that changes registers only. -/
theorem DisposeState.turn (h : DisposeState p H cell r a count m gone i u heap)
    (same : Keeps [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u) :
    DisposeState p H cell r a count m gone i w heap :=
  { h with
    u2 := (same 2 (by decide)).trans h.u2
    u18 := fun some => (same 18 (by decide)).trans (h.u18 some)
    u19 := (same 19 (by decide)).trans h.u19
    u20 := (same 20 (by decide)).trans h.u20
    u21 := (same 21 (by decide)).trans h.u21
    u22 := (same 22 (by decide)).trans h.u22
    kept := fun k mem => (same k (by revert k; decide)).trans (h.kept k mem) }

/-- The order of the returned blocks has no meaning. The next entry may be another one. -/
theorem DisposeState.next {back : List (Word × Nat)} {j : Nat}
    (h : DisposeState p H cell r a count m gone i u heap) (same : ∀ g, g ∈ gone ↔ g ∈ back)
    (u19 : w 19 = a + BitVec.ofNat 64 (24 * j))
    (kept : Keeps [2, 3, 4, 18, 20, 21, 22, 23, 24, 25, 26, 27] w u) :
    DisposeState p H cell r a count m back j w heap :=
  { h with
    u2 := (kept 2 (by decide)).trans h.u2
    u18 := fun some => (kept 18 (by decide)).trans (h.u18 some)
    u19 := u19
    u20 := (kept 20 (by decide)).trans h.u20
    u21 := (kept 21 (by decide)).trans h.u21
    u22 := (kept 22 (by decide)).trans h.u22
    kept := fun k mem => (kept k (by revert k; decide)).trans (h.kept k mem)
    since := h.since.wide fun g mem => (same g).mp mem
    away := fun g mem => h.away g ((same g).mpr mem)
    sizes := fun g mem => h.sizes g ((same g).mpr mem) }

/-- The state after one more returned block. -/
theorem DisposeState.freed (h : DisposeState p H cell r a count m gone i u heap)
    (guard : Fixed p.writable (cell, 8)) (taken : H.Owned m (r 2 - 4176#64) 4176) (some : 0 < n)
    (release : H.Release [(r 2 - 4176#64, 4096)] heap out d n) (still : Frozen p heap out)
    (off : Apart (d, n) (disposeStack r))
    (kept : Keeps [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u) :
    DisposeState p H cell r a count m (gone ++ [(d, n)]) i w out := by
  have own := h.since.mine (a := r 2 - 4176#64) (n := 4176) taken h.away
  have frame : Copy heap out (r 2 - 80#64) (r 2 - 80#64) 80 :=
    keeps_copy release.keeps (taken_part own (by region)) (by
      simpa using ⟨off.mono_right (by region), by region⟩)
  have still' := still
  have guards := fixed_copy still guard
  have since := h.since.returned release (S := [disposeStack r]) (by simpa using by region)
  obtain ⟨u2, u18, u19, u20, u21, u22, keep, s1, s8, s9, s18, s19, s20, s21, s22, sg, -, away,
    sizes, same⟩ := h.turn kept
  refine ⟨u2, u18, u19, u20, u21, u22, keep, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, since, ?_, ?_, same.trans still⟩
  · exact List.forall_mem_append.mpr ⟨away, by simpa using off⟩
  · exact List.forall_mem_append.mpr ⟨sizes, by simpa using some⟩

end BtcLean.Impl.ISA.RV64.Chain
