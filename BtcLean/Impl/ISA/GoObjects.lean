import BtcLean.Impl.ISA.GoOwned

/-!
  # Several objects of one Go routine

  A routine that allocates several objects owns all of them, and no two of
  them overlap.

  Checked claims:
  * The next allocation gives one more such object.
  * A write to some of the objects keeps the runtime's view of the heap.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine started in the memory `m`, and it owns the objects `rs` in the
memory `heap`. -/
structure GoObjects (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop)
    (rs : List (Word × Nat)) (m heap : Memory) : Prop where
  /-- The routine owns each object. -/
  owned : ∀ r ∈ rs, GoOwned p H a I r.1 r.2 heap
  /-- Each object was free at the start. -/
  free : ∀ r ∈ rs, ∀ i, i < r.2 → ¬H.live m (r.1 + word i)
  /-- No two objects overlap. -/
  apart : rs.Pairwise fun a b => DisjointRead a.1 a.2 b.1 b.2

namespace GoObjects

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {o : Word}
  {rs ws : List (Word × Nat)} {m heap out : Memory} {n cost more : Nat}

/-- At the start there are no objects. -/
theorem none : GoObjects p H a I [] m heap := ⟨nofun, nofun, .nil⟩

/-- The objects after some steps. -/
theorem after (h : GoObjects p H a I rs m heap) (grown : H.Grown cost heap out) :
    GoObjects p H a I rs m out := { h with owned := fun r mem => (h.owned r mem).after grown }

/-- One more allocation. -/
theorem add (h : GoObjects p H a I rs m heap) (before : H.Grown cost m heap)
    (grown : H.Grown more heap out) (own : GoOwned p H a I o n out)
    (free : ∀ i, i < n → ¬H.live heap (o + word i)) :
    GoObjects p H a I (rs ++ [(o, n)]) m out where
  owned r mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.owned r mem).after grown
    obtain rfl := List.mem_singleton.mp mem
    exact own
  free r mem i hi used := by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.free r mem i hi used
    obtain rfl := List.mem_singleton.mp mem
    exact free i hi (before.live _ used)
  apart := List.pairwise_append.mpr ⟨h.apart, List.pairwise_singleton _ _, fun r mem q one => by
    obtain rfl := List.mem_singleton.mp one
    exact ((h.owned r mem).miss free).flip⟩

/-- Writes to the objects cost nothing. -/
theorem wrote (h : GoObjects p H a I rs m heap) (writes : Changes ws heap out)
    (sub : ∀ w ∈ ws, w ∈ rs) : H.Grown 0 heap out :=
  .plain fun x mine => writes x fun w mem => by
    by_contra! inside
    have bad := ((h.owned w (sub w mem)).safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine

end GoObjects

end BtcLean.Impl.ISA
