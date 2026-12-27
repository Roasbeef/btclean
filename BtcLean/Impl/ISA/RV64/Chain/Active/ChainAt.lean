import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The active chain in the memory of Core on RV64

  The class `CChain` is a vector of pointers. The pointer at the place `h` is the entry of the
  active chain at the height `h`.

  Checked claims:
  * `ChainAt.copied`: the vector survives a step that keeps its bytes.
  * `ChainAt.place`: the program can load the entry at a height.
  * `height_form`, `vector_size`: small numbers survive the sign extension of 32 bits.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The vector at the address `c` holds the entries `active`, from the first block to the tip. Its
array starts at `a`. -/
structure ChainAt (p : Permissions) (c a : Word) (active : List Word) (m : Memory) : Prop where
  /-- The program may read the vector. -/
  shown : Shown p.readable 8 (c, 16)
  /-- The start of the array. -/
  first : readLE m c 8 = a
  /-- The end of the entries. -/
  last : readLE m (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * active.length)
  /-- The heights fit a signed number of 32 bits. -/
  short : active.length < 2 ^ 31
  /-- The program may read the array. -/
  array : Shown p.readable 8 (a, 8 * active.length)
  /-- The entries. -/
  items : ∀ i e, active[i]? = some e → readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = e

variable {p : Permissions} {c a : Word} {active : List Word} {m heap : Memory} {i n : Nat}

/-- The vector survives a step that keeps its bytes. -/
theorem ChainAt.copied (h : ChainAt p c a active m) (front : Copy m heap c c 16)
    (array : Copy m heap a a (8 * active.length)) : ChainAt p c a active heap := by
  obtain ⟨shown, first, last, short, read, items⟩ := h
  refine ⟨shown, by rv_fact, by rv_fact, short, read, fun i e item => ?_⟩
  have lt : i < active.length := (List.getElem?_eq_some_iff.mp item).1
  have := copy_slice (o := 8 * i) (k := 8) array (by omega)
  have old := items i e item
  rv_fact

/-- The program can load the entry at the height `i`. -/
theorem ChainAt.place (h : ChainAt p c a active m) (lt : i < active.length) :
    Shown p.readable 8 (a + BitVec.ofNat 64 i <<< 3, 8) ∧
      readLE m (a + BitVec.ofNat 64 i <<< 3) 8 = active[i] := by
  have item := h.items i _ (List.getElem?_eq_getElem lt)
  have cell : Shown p.readable 8 (a + BitVec.ofNat 64 (8 * i), 8) :=
    ⟨by
      have := h.array.aligned
      dsimp only at this ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, h.array.read.field (8 * i) 8 (by omega)⟩
  rw [show BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 i <<< 3 by
    rw [BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 i = w
    bv_decide] at item cell
  exact ⟨cell, item⟩

/-- A small number has 31 bits. -/
private theorem height_low (small : n < 2 ^ 31) : BitVec.ofNat 64 n < 2147483648#64 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A small height in the form of the program. -/
theorem height_form (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n ∧
      (BitVec.ofNat 64 n).toInt = n := by
  have value : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  have low := height_low small
  refine ⟨?_, by rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]⟩
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

/-- The number of entries that the program computes from the two pointers of a vector. -/
theorem vector_size (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.sshiftRight
      (a + BitVec.ofNat 64 (8 * n) - a) 3)) = BitVec.ofNat 64 n := by
  have low := height_low small
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

end BtcLean.Impl.ISA.RV64.Chain
