import BtcLean.Impl.ISA.Spend.TxFixture

/-!
  # Pointer and script storage for legacy btcd transactions

  A script address advances by the combined lengths of all earlier
  scripts. Zero-length scripts need no bytes. Each pointer slot is an
  independent eight-byte word, including the selected input slot.

  Checked claims:
  * Installing a slot's bytes suffices to read back its pointer.
  * Every script in a packed byte pool has its own length and contents.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Store one pointer per index in an array of little-endian words. -/
def slots (base : Word) (size : Nat) (ptr : Nat → Word) : Segment :=
  ⟨base, 8 * size, fun j => (ptr (j / 8) >>> (8 * (j % 8))).truncate 8⟩

/-- The word at a single installed array slot recovers the supplied pointer. -/
theorem slotAt {m : Memory} {base : Word} {size : Nat} {ptr : Nat → Word}
    (i : Nat) (hi : i < size)
    (bytes : ∀ j, j < (slots base size ptr).size → j / 8 = i →
      m (base + word j) = (slots base size ptr).byte j) :
    readLE m (base + word (8 * i)) 8 = ptr i := by
  have atByte (j : Nat) (hj : j < 8) :
      m (base + word (8 * i) + word j) = (ptr i >>> (8 * j)).truncate 8 := by
    have div : (8 * i + j) / 8 = i := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bytes _ (show 8 * i + j < 8 * size by omega) div]
    simp only [slots, div, show (8 * i + j) % 8 = j by omega]
  have same : store64 m (base + word (8 * i)) (ptr i) = m := by
    funext x
    unfold store64 storeLE
    dsimp only
    split
    · rename_i fit
      have h := atByte _ fit
      rw [word, word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at h
      exact h.symm
    · rfl
  exact same ▸ readLE_store64 m (base + word (8 * i)) (ptr i)

/-- A contiguous pool stores the original scripts in index order. -/
def pool (base : Word) (xs : List (List UInt8)) : Segment :=
  .image base (xs.flatten.map UInt8.toBitVec).toArray

/-- The first byte of a script follows all earlier scripts. -/
def scriptPtr (base : Word) (xs : List (List UInt8)) (i : Nat) : Word :=
  base + word (xs.take i).flatten.length

/-- Every in-bounds script byte is available at its offset from the script pointer. -/
theorem poolAt {m : Memory} {base : Word} {xs : List (List UInt8)}
    (installed : ∀ j, j < (pool base xs).size →
      m (base + word j) = (pool base xs).byte j)
    (i : Nat) (hi : i < xs.length) (k : Nat) (hk : k < xs[i].length) :
    m (scriptPtr base xs i + word k) = xs[i][k].toBitVec := by
  have decomp : xs.flatten =
      (xs.take i).flatten ++ (xs[i] ++ (xs.drop (i + 1)).flatten) := by
    conv => lhs; rw [← List.take_append_drop i xs]
    rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons]
  have index : (xs.take i).flatten.length + k < xs.flatten.length := by
    rw [decomp, List.length_append, List.length_append]
    omega
  rw [scriptPtr, BitVec.add_assoc, ← BitVec.ofNat_add, installed _ (by
    simpa only [pool, Segment.image, List.size_toArray, List.length_map] using index)]
  have value : xs.flatten[(xs.take i).flatten.length + k] = xs[i][k] := by
    simp only [decomp, List.getElem_append_right (show (xs.take i).flatten.length ≤
      (xs.take i).flatten.length + k by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem_append_left hk]
  have idx : (xs.take i).flatten.length + k < (xs.flatten.map UInt8.toBitVec).toArray.size :=
    by simpa only [List.size_toArray, List.length_map] using index
  simp only [pool, Segment.image, getElem!_pos, idx, List.getElem_toArray,
    List.getElem_map, value]

end BtcLean.Impl.ISA.Spend.TxFixture
