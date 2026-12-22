import RattleMemoryEvents

/-!
  # Physical bytes and virtual words

  The event relation permits successful translations that preserve
  natural alignment. We check the response contract against Rattle's
  ordinary byte memory separately from the page-table mechanism.

  Checked claims:
  * A contiguous mapping of the virtual bytes gives the required Rattle load value.
  * Every physical store byte matches the corresponding updated virtual byte.
  * After a store the two memories still agree throughout the mapped range.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private def value (bs : List Byte) : Nat :=
  bs.foldr (fun x rest => x.toNat + 2 ^ 8 * rest) 0

private theorem value_bound (bs : List Byte) : value bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => decide
  | cons x xs ih =>
    have bound : x.toNat < 256 := x.isLt
    change x.toNat + 256 * value xs < 2 ^ (8 * (xs.length + 1))
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    omega

private theorem last_byte (bs : List Byte) (x : Byte) :
    value (bs ++ [x]) = value bs + 2 ^ (8 * bs.length) * x.toNat := by
  induction bs with
  | nil => simp [value]
  | cons b bs ih =>
    change b.toNat + 2 ^ 8 * value (bs ++ [x]) =
      b.toNat + 2 ^ 8 * value bs + 2 ^ (8 * (bs.length + 1)) * x.toNat
    rw [ih, Nat.mul_add, Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * bs.length),
      Nat.pow_add, Nat.mul_assoc]

private theorem read_nat (m : Memory) (a : Word) (n : Nat) (bound : n ≤ 8) :
    (readLE m a n).toNat = value ((List.range n).map fun i => m (a + BitVec.ofNat 64 i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let byte := m (a + BitVec.ofNat 64 n)
    let bs := (List.range n).map fun i => m (a + BitVec.ofNat 64 i)
    have len : bs.length = n := by simp [bs]
    have low : value bs < 2 ^ (8*n) := len ▸ value_bound bs
    have high : 2 ^ (8*n) * byte.toNat < 2 ^ 64 := calc
      _ < 2 ^ (8*n) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left byte.isLt (Nat.two_pow_pos _)
      _ = 2 ^ (8*n + 8) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, last_byte, List.length_map,
      List.length_range, readLE, BitVec.toNat_or, ih (by omega), BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le (by decide), Nat.shiftLeft_eq, Nat.mul_comm byte.toNat,
      Nat.mod_eq_of_lt high, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt low, Nat.add_comm]

/-- Virtual bytes at `a` agree with contiguous physical bytes at `p`. -/
def BytesAt (ram : Contents) (m : Memory) (a : Word) (p n : Nat) : Prop :=
  ∀ i, i < n → ram.get (p + i) = m (a + BitVec.ofNat 64 i)

/-- Rattle's physical byte read supplies exactly the answer required by
the virtual memory contract for any read up to eight bytes. -/
theorem BytesAt.reply {ram : Contents} {m : Memory} {a : Word} {p n : Nat}
    (mapped : BytesAt ram m a p n) (bound : n ≤ 8) :
    ram.read (8 * (List.range' p n).length) (List.range' p n) =
      Bits.zext _ (readLE m a n) := by
  have bytes : (List.range' p n).map ram.get =
      (List.range n).map fun i => m (a + BitVec.ofNat 64 i) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_range]
    exact mapped i (by simpa using hi)
  apply BitVec.eq_of_toNat_eq
  simp only [Contents.read, Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat, Bits.zext,
    bytes, BitVec.toNat_ofNat, BitVec.toNat_setWidth, read_nat m a n bound, value]

/-- Each byte supplied by the store request has its translated address
and the value at the same offset after `storeLE`. -/
theorem store_bytes (m : Memory) (a v : Word) (p n : Nat) (bound : n ≤ 8) :
    Loc.place (List.range' p n) v =
      (List.range n).map fun i => (p + i, storeLE n m a v (a + BitVec.ofNat 64 i)) := by
  unfold Loc.place
  apply List.ext_getElem
  · simp
  intro i _ hi
  have below : i < n := by simpa using hi
  have eq : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range', Nat.one_mul,
    Nat.zero_add, List.getElem_range, storeLE, BitVec.add_comm a, BitVec.add_sub_cancel,
    eq, below, ↓reduceIte, Bits.lane, Bits.slice, Bits.zext]

private theorem stored {ram : Contents} {p i n : Nat} (f : Nat → Byte) (hi : i < n) :
    (ram.write ((List.range n).map fun j => (p + j, f j))).get (p + i) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, Contents.write, List.foldl_append]
    change ((ram.write _).set (p + n) (f n)).get (p + i) = _
    rw [Table.get_set]
    by_cases last : i = n
    · subst i
      simp
    rw [ite_eq_right (by simpa using last)]
    exact ih (by omega)

/-- Applying the store request to Rattle's contents yields exactly the
updated virtual bytes throughout the translated range. -/
theorem store_agrees (ram : Contents) (m : Memory) (a v : Word) (p n : Nat) (bound : n ≤ 8) :
    BytesAt (ram.write (Loc.place (List.range' p n) v)) (storeLE n m a v) a p n := by
  rw [store_bytes m a v p n bound]
  intro i hi
  exact stored (fun j => storeLE n m a v (a + BitVec.ofNat 64 j)) hi

#assert_axioms store_agrees
#assert_axioms BytesAt.reply
#assert_axioms store_bytes

end BtcLean.Impl.ISA.X86.Rattle
