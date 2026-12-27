import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.RV64.Decode.ItemFields
import BtcLean.Impl.ISA.RV64.Decode.RowsRead

/-!
  # The witness items that btcd has read

  Checked claims:

  * `ItemsRead.same`: stores to other places keep the items.
  * `ItemsRead.snoc`: one more item.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Go

variable {G : Program} {m heap : Memory} {d a p : Word} {K K' : List (Word × Nat)}
  {xs : List (CountedList UInt8)} {x : CountedList UInt8} {ps : Nat → Word}

/-- The array at `d` has the slices of the items `xs`. The bytes of item `j` are at `ps j`,
inside the ranges `K`. -/
structure ItemsRead (G : Program) (m : Memory) (d : Word) (K : List (Word × Nat))
    (xs : List (CountedList UInt8)) (ps : Nat → Word) : Prop where
  /-- The slices and the bytes. -/
  items : ∀ j, ∀ lt : j < xs.length, ItemFields (d + BitVec.ofNat 64 (24 * j)) m (ps j) xs[j]
  /-- The places of the bytes. -/
  inside : ∀ j, ∀ lt : j < xs.length, Inside [(ps j, xs[j].val.length)] K
  /-- The program may read the bytes. -/
  shown : ∀ j, ∀ lt : j < xs.length, Shown G.p.readable 1 (ps j, xs[j].val.length)

/-- An item only depends on its slice and on its bytes. -/
theorem ItemFields.same (h : ItemFields a m p x) (one : Same (a, 24) m heap)
    (two : Same (p, x.val.length) m heap) : ItemFields a heap p x where
  ptr := (one.read (by region)).trans h.ptr
  len := (one.read (by region)).trans h.len
  cap := (one.read (by region)).trans h.cap
  bytes := Symbolic.Bytes.same h.bytes rfl two

/-- Stores to other places keep the items. -/
theorem ItemsRead.same (h : ItemsRead G m d K xs ps) (one : Same (d, 24 * xs.length) m heap)
    (two : ∀ u ∈ K, Same u m heap) (sub : Inside K K') : ItemsRead G heap d K' xs ps where
  items j lt := (h.items j lt).same (fun x hit => one x
    (RV64.Chain.part_slice (Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt lt)) x hit))
      (same_inside (h.inside j lt) two)
  inside j lt q mem x hit := by
    obtain ⟨u, at_, other⟩ := h.inside j lt q mem x hit
    exact sub u at_ x other
  shown := h.shown

/-- One more item. -/
theorem ItemsRead.snoc (h : ItemsRead G m d K xs ps)
    (item : ItemFields (d + BitVec.ofNat 64 (24 * xs.length)) m p x)
    (inside : Inside [(p, x.val.length)] K) (shown : Shown G.p.readable 1 (p, x.val.length)) :
    ItemsRead G m d K (xs ++ [x]) fun j => if j < xs.length then ps j else p := by
  have few {j : Nat} (lt : j < (xs ++ [x]).length) : j < xs.length ∨ j = xs.length := by
    rw [List.length_append, List.length_singleton] at lt
    omega
  constructor
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.items j low
    · simpa using item
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.inside j low
    · simpa using inside
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.shown j low
    · simpa using shown

end BtcLean.Impl.ISA.RV64.Decode
