import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.Symbolic.Reads
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # Loops over the words of a number

  The arithmetic of 256-bit numbers handles one 32-bit word per step. These
  facts say what a store to one word does to all of them.

  Checked claims:
  * `read_store_word`, `limb_store`: a store changes one word of a number.
  * `total_store`: it does not change the sum of the words below.
  * `limb_changes`: changes elsewhere keep every word.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {m heap : Memory} {a v : Word} {i j k : Nat} {rs : List (Word × Nat)}

private theorem apart_words (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) (ne : j ≠ i) :
    Apart (a + BitVec.ofNat 64 (4 * i), 4) (a + BitVec.ofNat 64 (4 * j), 4) := by
  intro x one two
  simp only [Hits, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two
  omega

/-- A loaded word of a number. -/
theorem readLE_limb (m : Memory) (a : Word) (i : Nat) :
    readLE m (a + BitVec.ofNat 64 (4 * i)) 4 = BitVec.ofNat 64 (limb m a i) := by
  rw [limb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A loaded word after a store to word `i`. -/
theorem read_store_word (m : Memory) (a v : Word) (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) :
    readLE (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) (a + BitVec.ofNat 64 (4 * j)) 4 =
      if j = i then (v.setWidth 32).setWidth 64 else readLE m (a + BitVec.ofNat 64 (4 * j)) 4 := by
  split_ifs with h
  · subst h
    exact read_four ..
  · exact read_miss (apart_words hi hj h) ..

/-- A store to word `i` changes only this word. -/
theorem limb_store (m : Memory) (a v : Word) (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) :
    limb (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) a j =
      if j = i then v.toNat % 2 ^ 32 else limb m a j := by
  rw [limb, read_store_word m a v hi hj]
  split_ifs
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  · rfl

/-- A store to word `i` keeps the sum of the words below. -/
theorem total_store (m : Memory) (a v : Word) (hi : i < 2 ^ 30) (le : k ≤ i) :
    total (limb (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) a) k = total (limb m a) k :=
  total_congr fun j lt => by
    rw [limb_store m a v hi (by omega), ite_eq_right (by omega)]

/-- Changes elsewhere keep a word. -/
theorem limb_changes (c : Changes rs m heap)
    (h : Clear rs (a + BitVec.ofNat 64 (4 * i)) 4) : limb heap a i = limb m a i := by
  rw [limb, limb, read_changes c h]

end BtcLean.Impl.ISA.Symbolic
