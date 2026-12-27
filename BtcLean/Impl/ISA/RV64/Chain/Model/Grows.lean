import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import BtcLean.Impl.ISA.RV64.Chain.Model.Arena

/-!
  # Steps of the simple library

  Checked claims:
  * Writes to the ranges of a call are such a step, and steps compose.
  * `Grows.returned`: a step gives the conclusion of a contract.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- A function of the library that was called with the stack pointer `sp` has
changed `m` to `out`. It may write the ranges `rs` and take `cost` bytes from
the heap. -/
structure Grows (sp : Word) (rs : List (Word × Nat)) (cost : Nat) (m out : Memory) : Prop where
  /-- It writes only writable bytes. -/
  frozen : Frozen access m out
  /-- Bytes in use stay in use. -/
  live : ∀ x, heap.live m x → heap.live out x
  /-- The heap has shrunk by at most the cost. -/
  room : heap.room m ≤ heap.room out + cost
  /-- All other bytes in use are unchanged. -/
  kept : ∀ x, heap.Safe sp m x → Outside rs x → out x = m x

variable {serve : Word → State → State} {S : Given} {sp : Word} {rs w : List (Word × Nat)}
  {cost c d : Nat} {m out last : Memory} {pc : Word} {r q : Nat → Word}
  {result : (Nat → Word) → Memory → Prop}

/-- Nothing changes. -/
theorem Grows.refl : Grows sp rs 0 m m := ⟨.refl, fun _ h => h, le_rfl, fun _ _ _ => rfl⟩

/-- A larger cost is no error. -/
theorem Grows.le (h : Grows sp rs c m out) (le : c ≤ d) : Grows sp rs d m out :=
  ⟨h.frozen, h.live, h.room.trans (Nat.add_le_add_left le _), h.kept⟩

/-- Two steps. -/
theorem Grows.trans (h : Grows sp rs c m out) (k : Grows sp rs d out last) :
    Grows sp rs (c + d) m last where
  frozen x fixed := (k.frozen x fixed).trans (h.frozen x fixed)
  live x used := k.live x (h.live x used)
  room := by
    have := h.room
    have := k.room
    omega
  kept x safe off := (k.kept x ⟨h.live x safe.live, safe.user, safe.high⟩ off).trans
    (h.kept x safe off)

/-- Writes to ranges that hold no record keep the ranges in use and the room. -/
theorem view_changes (writes : Changes w m out)
    (able : ∀ r ∈ w, ∀ x, Hits r x → ¬heap.records x) :
    heap.live out = heap.live m ∧ heap.room out = heap.room m :=
  heap.view m out fun x mine => writes x (outside_iff.mpr fun r mem hit => able r mem x hit mine)

/-- Writes that the caller allows or does not see. -/
theorem Grows.writes (writes : Changes w m out)
    (able : ∀ r ∈ w, ∀ x, Hits r x → access.writable x ∧ ¬heap.records x)
    (mine : ∀ r ∈ w, ∀ x, Hits r x → heap.Safe sp m x → ¬Outside rs x) :
    Grows sp rs 0 m out := by
  obtain ⟨live, room⟩ := view_changes writes fun r mem x hit => (able r mem x hit).2
  exact {
    frozen := fun _ fixed => writes _
      (outside_iff.mpr fun r mem hit => fixed (able r mem _ hit).1)
    live := fun _ used => by rwa [live]
    room := by rw [room]; exact le_rfl
    kept := fun _ safe off => writes _
      (outside_iff.mpr fun r mem hit => mine r mem _ hit safe off) }

/-- Writes to the ranges of the call. -/
theorem Grows.stores (writes : Changes w m out) (able : ∀ r ∈ w, Able (program serve) S r)
    (sub : ∀ r ∈ w, r ∈ rs) : Grows sp rs 0 m out :=
  .writes writes (fun r mem x hit => ⟨(able r mem x hit).1, (able r mem x hit).2.1⟩)
    fun r mem _ hit _ off => outside_iff.mp off r (sub r mem) hit

/-- A step of the library and its registers give the conclusion of a contract. -/
theorem Grows.returned (h : Grows (r 2) rs cost m out) (top : q 2 = r 2) (thread : q 27 = r 27)
    (ok : result q out) :
    Returned (program serve) ⟨pc, r, m⟩ rs cost result ⟨r 1, q, out⟩ where
  at_ := rfl
  top := top
  thread := thread
  live := h.live
  room := h.room
  tidy := trivial
  kept := h.kept
  out := ok

end BtcLean.Impl.ISA.RV64.Chain.Model
