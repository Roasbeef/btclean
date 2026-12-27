import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # Byte strings in memory

  Checked claims:
  * An unchanged range keeps its bytes, and a copied range has the bytes of its
    source.
  * Two byte strings behind each other are one byte string.
  * Two ranges that do not meet have different addresses.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

variable {m heap : Memory} {a b : Word} {n k : Nat} {xs ys : List UInt8}

/-- An unchanged range keeps its bytes. -/
theorem Bytes.same (h : Bytes m a xs) (size : xs.length = n) (same : Same (a, n) m heap) :
    Bytes heap a xs := fun i lt => (same.byte (size ▸ lt)).trans (h i lt)

/-- A copied range has the bytes of its source. -/
theorem Bytes.copy (h : Bytes m a xs) (size : xs.length ≤ n) (copy : Copy m heap b a n) :
    Bytes heap b xs := fun i lt => (copy i (by omega)).trans (h i lt)

/-- Two byte strings behind each other. -/
theorem Bytes.append (one : Bytes m a xs) (two : Bytes m (a + BitVec.ofNat 64 xs.length) ys) :
    Bytes m a (xs ++ ys) := by
  intro i lt
  rw [List.length_append] at lt
  by_cases first : i < xs.length
  · rw [List.getElem_append_left first]
    exact one i first
  · have := two (i - xs.length) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
    rw [List.getElem_append_right (by omega)]
    exact this

/-- Two ranges that do not meet have different addresses. -/
theorem ne_of_apart (h : Apart (a, n) (b, k)) (some : 0 < n) (some' : 0 < k) : a ≠ b := by
  rintro rfl
  exact h a (by simpa [Hits] using some) (by simpa [Hits] using some')

end BtcLean.Impl.ISA.Symbolic
