import BtcLean.Impl.ISA.PieceCopy

/-!
  # Joining and splitting byte strings in memory

  Checked claims:
  * Two adjacent slices make one slice.
  * A slice is given by its bytes.
  * One more stored byte extends a slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {a : Word} {n k i : Nat} {bytes : List UInt8} {b : UInt8}

private theorem count (small : n < 2 ^ 64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The length of a slice. -/
theorem slice_length (m : Memory) (a : Word) (small : n < 2 ^ 64) :
    (ShaReply.argument m a (word n)).length = n := by
  rw [ShaReply.argument, List.length_ofFn, count small]

/-- One byte of a slice. -/
theorem slice_byte (h : ShaReply.argument m a (word n) = bytes)
    (lt : i < bytes.length) : m (a + word i) = bytes[i].toBitVec := by
  subst h
  simp [ShaReply.argument]

/-- One byte of a stored word. -/
theorem storeLE_byte (m : Memory) (a v : Word) (lt : i < n) (small : n < 2 ^ 64) :
    storeLE n m a v (a + word i) = (v >>> (8 * i)).truncate 8 := by
  have at_ : (a + word i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, count (by omega)]
  simp only [storeLE, at_, ite_eq_left lt]

/-- Two slices with the same bytes are equal. -/
theorem slice_congr {b : Word} (small : n < 2 ^ 64)
    (same : ∀ i < n, heap (a + word i) = m (b + word i)) :
    ShaReply.argument heap a (word n) = ShaReply.argument m b (word n) := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [same i.val (lt_of_lt_of_eq i.isLt (count small))]

/-- Adjacent slices join. -/
theorem slice_append (m : Memory) (a : Word) (small : n + k < 2 ^ 64) :
    ShaReply.argument m a (word (n + k)) =
      ShaReply.argument m a (word n) ++ ShaReply.argument m (a + word n) (word k) := by
  apply List.ext_getElem
  · rw [List.length_append, slice_length m a small, slice_length m a (by omega),
      slice_length m _ (by omega)]
  · intro i left right
    rw [slice_length m a small] at left
    by_cases lt : i < n
    · rw [List.getElem_append_left (by rwa [slice_length m a (by omega)])]
      simp [ShaReply.argument]
    · rw [List.getElem_append_right (by rw [slice_length m a (by omega)]; omega)]
      simp only [ShaReply.argument, List.getElem_ofFn, List.length_ofFn, count
        (show n < 2 ^ 64 by omega)]
      rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, show n + (i - n) = i by omega]

/-- A slice of one byte. -/
theorem slice_one (m : Memory) (a : Word) :
    ShaReply.argument m a (word 1) = [UInt8.ofBitVec (m a)] := by
  simp [ShaReply.argument, word]

/-- One more byte extends a slice. -/
theorem slice_snoc (small : n + 1 < 2 ^ 64) (old : ShaReply.argument m a (word n) = bytes)
    (same : ∀ i < n, heap (a + word i) = m (a + word i))
    (new : heap (a + word n) = b.toBitVec) :
    ShaReply.argument heap a (word (n + 1)) = bytes ++ [b] := by
  rw [slice_append heap a small, slice_congr (by omega) same, old, slice_one, new]

end BtcLean.Impl.ISA
