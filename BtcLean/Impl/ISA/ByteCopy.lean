import BtcLean.Impl.ISA.Changes

/-!
  # A byte loop that copies one range to another

  Core's prevector code copies scripts one byte at a time. Every loop
  stores to the next destination byte and leaves the source alone.

  Checked claims:
  * One more store extends the copied prefix by one byte.
  * A complete copy gives the destination the source's byte slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first `i` of `n` bytes have been copied since the memory `m`. -/
structure ByteCopy (m heap : Memory) (dst src : Word) (n i : Nat) : Prop where
  /-- Only the destination has changed. -/
  changes : Changes [(dst, n)] m heap
  /-- The prefix has the source's old bytes. -/
  bytes : ∀ j < i, heap (dst + word j) = m (src + word j)

variable {m heap : Memory} {dst src : Word} {n i : Nat}

/-- Nothing has been copied yet. -/
theorem ByteCopy.start : ByteCopy m m dst src n 0 := ⟨.refl, fun _ lt => absurd lt (by omega)⟩

private theorem distance {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (ne : i ≠ j) :
    1 ≤ (dst + word i - (dst + word j)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, word, word, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Storing the next source byte extends the copied prefix. -/
theorem ByteCopy.step (h : ByteCopy m heap dst src n i) (lt : i < n) (fits : n < 2 ^ 64)
    (apart : DisjointRead dst n src n) (v : Word)
    (value : v.truncate 8 = heap (src + word i)) :
    ByteCopy m (storeLE 1 heap (dst + word i) v) dst src n (i + 1) := by
  have source : heap (src + word i) = m (src + word i) :=
    h.changes.byte (Clear.single apart) lt
  refine ⟨h.changes.trans (Changes.store (off := i) (List.mem_singleton.mpr rfl) (by omega) rfl
    _ _), fun j lt' => ?_⟩
  by_cases eq : j = i
  · subst eq
    rw [← source, ← value]
    simp [storeLE]
  · rw [← h.bytes j (by omega)]
    have := distance (dst := dst) (i := j) (j := i) (by omega) (by omega) eq
    simp only [storeLE]
    rw [ite_eq_right (by omega)]

/-- A complete copy is a copy of the byte slice. -/
theorem ByteCopy.argument (h : ByteCopy m heap dst src n n) (fits : n < 2 ^ 64) :
    ShaReply.argument heap dst (word n) = ShaReply.argument m src (word n) := by
  unfold ShaReply.argument
  congr 1
  funext j
  have lt := j.isLt
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at lt
  rw [h.bytes j.val lt]

end BtcLean.Impl.ISA
