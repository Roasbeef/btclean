import BtcLean.Impl.ISA.Initial

/-!
  # Consecutive register spills

  A linked helper can save dozens of registers across a call. Reading
  one slot need only use its index and the size of the whole spill area.

  Checked claims:
  * The stores affect only the consecutive eight-byte slots.
  * Each slot contains exactly the corresponding incoming word when
    the slots fit in the address space.
-/

namespace BtcLean.Impl.ISA.Spill

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

/-- Write successive full words starting at a byte offset within the frame. -/
def save (sp : Word) (off : Nat) (m : Memory) : List Word → Memory
  | [] => m
  | x :: xs => save sp (off + 8) (store64 m (sp + word off) x) xs

/-- A read disjoint from the sequence of slots retains its incoming value. -/
theorem framed (sp : Word) (off : Nat) (m : Memory) (xs : List Word) :
    Framed m (save sp off m xs) (sp + word off) (8 * xs.length) := by
  intro a n safe
  induction xs generalizing off m with
  | nil => rfl
  | cons x xs ih =>
    rw [save]
    simp only [List.length_cons] at safe
    have tail := safe.storeField 8 (8 * xs.length) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at tail
    exact (ih (off + 8) _ tail).trans
      (DisjointRead.read_store (size := 8) (fun j hj => le_trans (by omega) (safe j hj)) m x)

/-- The slot at an in-bounds index reads back the corresponding word. -/
theorem read (sp : Word) (off : Nat) (m : Memory) (xs : List Word)
    (fits : 8 * xs.length ≤ 2 ^ 64) (i : Nat) (hi : i < xs.length) :
    readLE (save sp off m xs) (sp + word (off + 8 * i)) 8 = xs[i] := by
  induction xs generalizing off m i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.length_cons] at fits hi
    rw [save]
    cases i with
    | zero =>
      have safe : DisjointRead (sp + word off) 8 (sp + word (off + 8)) (8 * xs.length) := by
        apply DisjointRead.atOffsets
        intro j
        rw [word, word, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off),
          BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        · omega
        · omega
      exact (framed sp (off + 8) _ xs _ _ safe.flip).trans (readLE_store64 ..)
    | succ j =>
      rw [show off + 8 * (j + 1) = off + 8 + 8 * j by omega]
      exact ih (off + 8) _ (by omega) j (by omega)

/-- A word-aligned load from within the spill range yields the word
at the corresponding index. The offset is relative to the frame. -/
theorem slot (sp : Word) (off : Nat) (m : Memory) (xs : List Word)
    (fits : 8 * xs.length ≤ 2 ^ 64) (k : Word) (lo : off ≤ k.toNat)
    (aligned : (k.toNat - off) % 8 = 0) (hi : k.toNat < off + 8 * xs.length) :
    readLE (save sp off m xs) (sp + k) 8 = xs[(k.toNat - off) / 8]'(by omega) := by
  have addr : word (off + 8 * ((k.toNat - off) / 8)) = k := by
    rw [show off + 8 * ((k.toNat - off) / 8) = k.toNat by omega, word]
    simp
  have value := read sp off m xs fits ((k.toNat - off) / 8) (by omega)
  rw [addr] at value
  exact value

end BtcLean.Impl.ISA.Spill
