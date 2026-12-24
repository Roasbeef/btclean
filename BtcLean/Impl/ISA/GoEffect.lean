import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.GoAssert

/-!
  # What a piece of a Go routine may do to memory

  A routine writes its frame, objects that it allocated, and the digest that
  it was given. Library calls also change the runtime's records and the unused
  stack. One relation bounds all of this between two memories, so the same
  rules join machine code and library calls.

  Checked claims:
  * Effects compose, and their costs add up.
  * A write to an object that was free at the start is not visible.
  * The effect of a callee is an effect of its caller.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- One range lies inside another. -/
def Inside (r q : Word × Nat) : Prop := ∃ off, r.1 = q.1 + word off ∧ off + r.2 ≤ q.2

/-- A byte outside a range is outside its parts. -/
theorem Inside.outside {r q : Word × Nat} {x : Word} (h : Inside r q)
    (off : q.2 ≤ (x - q.1).toNat) : r.2 ≤ (x - r.1).toNat := by
  obtain ⟨k, eq, le⟩ := h
  have small : k < 2 ^ 64 := by have := (x - q.1).isLt; omega
  have dist : x - r.1 = x - q.1 - word k := by rw [eq, BitVec.sub_sub]
  have size : (word k).toNat = k := Nat.mod_eq_of_lt small
  rw [dist, BitVec.toNat_sub_of_le (show word k ≤ x - q.1 from by
    change (word k).toNat ≤ (x - q.1).toNat
    omega), size]
  omega

/-- A range is inside itself. -/
theorem Inside.refl (r : Word × Nat) : Inside r r := ⟨0, (BitVec.add_zero _).symm, by omega⟩

/-- The effect of some steps at one stack pointer. Apart from the listed
ranges, only bytes change that the runtime may change. -/
structure GoEffect (p : Permissions) (C : GoAssert) (H : GoHeap) (sp : Word)
    (rs : List (Word × Nat)) (cost : Nat) (m heap : Memory) : Prop where
  /-- Bytes in use stay in use, and at most the cost was taken. -/
  grown : H.Grown cost m heap
  /-- Safe bytes outside the ranges keep their values. -/
  kept : ∀ x, H.Safe sp m x → Outside rs x → heap x = m x
  /-- Method tables stay in place. -/
  tables : ∀ tab, C.Table p H m tab → C.Table p H heap tab
  /-- The assertion cache stays valid. -/
  cached : C.Cached p H m → C.Cached p H heap

namespace GoEffect

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {sp sp' o x : Word}
  {rs qs : List (Word × Nat)} {cost next n : Nat} {m heap out : Memory}

/-- Nothing happens without a step. -/
theorem refl : GoEffect p C H sp rs 0 m m := ⟨.refl, fun _ _ _ => rfl, fun _ h => h, fun h => h⟩

/-- Two effects in a row. -/
theorem trans (h : GoEffect p C H sp rs cost m heap) (k : GoEffect p C H sp rs next heap out) :
    GoEffect p C H sp rs (cost + next) m out where
  grown := h.grown.trans k.grown
  kept x safe off := (k.kept x (safe.grown h.grown) off).trans (h.kept x safe off)
  tables tab t := k.tables tab (h.tables tab t)
  cached c := k.cached (h.cached c)

/-- A larger cost is also a bound. -/
theorem weaken (h : GoEffect p C H sp rs cost m heap) (le : cost ≤ next) :
    GoEffect p C H sp rs next m heap :=
  { h with grown := ⟨h.grown.live, by have := h.grown.room; omega⟩ }

/-- The same steps seen from a higher stack pointer, with other ranges that
cover the old ones. -/
theorem wider (h : GoEffect p C H sp' rs cost m heap) (le : sp'.toNat ≤ sp.toNat)
    (cover : ∀ x, H.Safe sp m x → Outside qs x → Outside rs x) :
    GoEffect p C H sp qs cost m heap :=
  { h with kept := fun x safe off => h.kept x (safe.deeper le) (cover x safe off) }

/-- Larger ranges are also a bound. -/
theorem mono (h : GoEffect p C H sp rs cost m heap) (sub : ∀ r ∈ rs, ∃ q ∈ qs, Inside r q) :
    GoEffect p C H sp qs cost m heap :=
  h.wider le_rfl fun x _ off r mem => by
    obtain ⟨q, one, inner⟩ := sub r mem
    exact inner.outside (off q one)

/-- Writes that spare the records cost nothing. -/
theorem plain (same : ∀ x, H.records x → heap x = m x)
    (kept : ∀ x, H.Safe sp m x → Outside rs x → heap x = m x) :
    GoEffect p C H sp rs 0 m heap :=
  ⟨.plain same, kept, fun _ t => t.same same, fun c => c.same same⟩

/-- Writes inside ranges that hold no record. -/
theorem changes (h : Changes rs m heap) (records : ∀ x, H.records x → Outside rs x) :
    GoEffect p C H sp rs 0 m heap :=
  plain (fun x mine => h x (records x mine)) fun x _ off => h x off

/-- Later steps may also change an object that was free at the start. -/
theorem absorb (h : GoEffect p C H sp rs cost m heap) (free : ∀ i, i < n → ¬H.live m (o + word i))
    (k : GoEffect p C H sp ((o, n) :: rs) next heap out) :
    GoEffect p C H sp rs (cost + next) m out where
  grown := h.grown.trans k.grown
  kept x safe off := by
    refine (k.kept x (safe.grown h.grown) fun r mem => ?_).trans (h.kept x safe off)
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only
      by_contra! inside
      have bad := free _ inside
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at bad
      exact bad safe.live
    · exact off r mem
  tables tab t := k.tables tab (h.tables tab t)
  cached c := k.cached (h.cached c)

/-- Writes to an object that was free at the start. -/
theorem fresh (h : GoEffect p C H sp rs cost m heap) (free : ∀ i, i < n → ¬H.live m (o + word i))
    (writes : Changes [(o, n)] heap out) : GoEffect p C H sp rs cost m out := by
  have spare := GoHeap.free_spare free writes
  have same : ∀ x, H.records x → out x = heap x := fun x mine => spare x (H.self m x mine)
  exact {
    grown := h.grown.then same
    kept := fun x safe off => (spare x safe.live).trans (h.kept x safe off)
    tables := fun tab t => (h.tables tab t).same same
    cached := fun c => (h.cached c).same same }

end GoEffect

end BtcLean.Impl.ISA
