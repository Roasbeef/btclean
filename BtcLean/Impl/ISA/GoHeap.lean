import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.Access

/-!
  # The Go runtime's view of memory across several allocations

  A routine that allocates more than once needs each new buffer to miss the
  earlier ones. The runtime knows the bytes in use from records that it keeps
  in memory. This module states what a caller may assume about that view. It
  leaves the format of the records open.

  Checked claims:
  * Writes that avoid the records keep the bytes in use and the room left.
  * Costs add up over consecutive steps.
  * A buffer that was free is outside every range in use.
  * A new buffer is among the bytes that later runtime calls leave alone.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The bytes in use and the room left, as the runtime's records give them. -/
structure GoHeap where
  /-- The addresses of the runtime's own records. -/
  records : Word → Prop
  /-- The bytes in use according to a memory's records. This covers globals,
  code, stacks and heap objects. -/
  live : Memory → Word → Prop
  /-- The number of bytes that the runtime can still hand out. -/
  room : Memory → Nat
  /-- What an allocation of a given size takes from the room. -/
  charge : Nat → Nat
  /-- The lowest address of the current goroutine's stack. -/
  floor : Nat
  /-- The records are in use. -/
  self : ∀ m x, records x → live m x
  /-- The nil address is never handed out. -/
  nil : ∀ m, live m 0
  /-- The view depends only on the records. -/
  view : ∀ m heap : Memory, (∀ x, records x → heap x = m x) →
    live heap = live m ∧ room heap = room m

namespace GoHeap

variable {H : GoHeap} {m heap out : Memory} {sp a b x : Word} {n k cost more : Nat}

/-- A byte that a runtime call made at this stack pointer leaves alone. The
runtime may change its records and the unused stack below the caller. -/
structure Safe (H : GoHeap) (sp : Word) (m : Memory) (x : Word) : Prop where
  /-- The byte is in use. -/
  live : H.live m x
  /-- It is not a record of the runtime. -/
  user : ¬H.records x
  /-- It does not lie in the unused part of the stack. -/
  high : x.toNat < H.floor ∨ sp.toNat ≤ x.toNat

/-- The view after some steps: no byte in use was given up, and at most the
stated room was taken. -/
structure Grown (H : GoHeap) (cost : Nat) (m heap : Memory) : Prop where
  /-- Bytes in use stay in use. -/
  live : ∀ x, H.live m x → H.live heap x
  /-- The room shrinks by at most the cost. -/
  room : H.room m ≤ H.room heap + cost

/-- Nothing changes without a step. -/
theorem Grown.refl : Grown H 0 m m := ⟨fun _ h => h, le_rfl⟩

/-- The costs of consecutive steps add up. -/
theorem Grown.trans (h : Grown H cost m heap) (k : Grown H more heap out) :
    Grown H (cost + more) m out :=
  ⟨fun x l => k.live x (h.live x l), by have := h.room; have := k.room; omega⟩

/-- Writes that avoid the records cost nothing. -/
theorem Grown.plain (same : ∀ x, H.records x → heap x = m x) : Grown H 0 m heap := by
  obtain ⟨live, room⟩ := H.view m heap same
  exact ⟨fun x h => by rwa [live], by rw [room]; omega⟩

/-- A plain step after others keeps their cost. -/
theorem Grown.then (h : Grown H cost m heap) (same : ∀ x, H.records x → out x = heap x) :
    Grown H cost m out := by simpa using h.trans (.plain same)

/-- A byte that is safe before some steps is safe after them. -/
theorem Safe.grown (h : H.Safe sp m x) (g : Grown H cost m heap) : H.Safe sp heap x :=
  ⟨g.live x h.live, h.user, h.high⟩

/-- A call from a deeper frame leaves at least the same bytes alone. -/
theorem Safe.deeper (h : H.Safe sp m x) (le : a.toNat ≤ sp.toNat) : H.Safe a m x :=
  ⟨h.live, h.user, h.high.imp_right le.trans⟩

/-- A free range lies outside every range in use. -/
theorem free_apart (free : ∀ i, i < n → ¬H.live m (a + BitVec.ofNat 64 i))
    (used : Span (H.live m) b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := free _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact bad (used.2 i hi)

/-- Writes to a free range spare every byte in use. -/
theorem free_spare (free : ∀ i, i < n → ¬H.live m (a + BitVec.ofNat 64 i))
    (writes : Changes [(a, n)] heap out) : ∀ x, H.live m x → out x = heap x := by
  intro x used
  refine writes x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  dsimp only
  by_contra! inside
  have bad := free _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad used

/-- A new buffer is safe from the next runtime calls. The whole stack of the
goroutine counts as in use, so the buffer lies outside it. -/
theorem fresh_safe (stack : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < sp.toNat → H.live m x)
    (free : ¬H.live m x) (used : H.live heap x) : H.Safe sp heap x where
  live := used
  user mine := free (H.self _ _ mine)
  high := by
    by_contra! inside
    exact free (stack x inside.1 inside.2)

end GoHeap

end BtcLean.Impl.ISA
