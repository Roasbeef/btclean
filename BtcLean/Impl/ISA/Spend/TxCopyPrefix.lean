import BtcLean.Impl.ISA.Initial

/-!
  # Copying a transaction vector into ordered local records

  The pointer vector and its record storage are separate allocations.
  After each iteration, each completed pointer names the corresponding
  row, with the same bytes as its source in the initial memory.

  Checked claims:
  * Writes outside both prefixes preserve the copied records.
  * Storing the next record and publishing its pointer extends the
    checked prefix by one slot.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- For each populated slot, the new pointer reaches a byte-for-byte
copy of that particular source record at its own new address. -/
def Prefix (source : Memory) (slot : Nat → Word) (table rows : Word)
    (stride count : Nat) (m : Memory) : Prop :=
  ∀ j, j < count →
    readLE m (table + word (8 * j)) 8 = rows + word (stride * j) ∧
    ∀ k, k < stride → m (rows + word (stride * j) + word k) = source (slot j + word k)

variable {source m tmp dest : Memory} {slot : Nat → Word}
  {table rows base : Word} {stride n size : Nat}

/-- An empty destination has no published slots. -/
theorem Prefix.empty : Prefix source slot table rows stride 0 m :=
  fun _ lt => False.elim (Nat.not_lt_zero _ lt)

/-- A write outside both active prefixes leaves every completed
pointer and record unchanged. -/
theorem Prefix.after (done : Prefix source slot table rows stride n m)
    (frame : Framed m dest base size)
    (pointers : DisjointRead base size table (8 * n))
    (records : DisjointRead base size rows (stride * n)) :
    Prefix source slot table rows stride n dest := by
  intro j hj
  obtain ⟨head, data⟩ := done j hj
  have prior (width : Nat) : width * j + width ≤ width * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left width hj
  exact ⟨(frame _ _ (pointers.field _ _ (prior 8))).trans head,
    fun k hk => (frame.byte (records.field _ _ (prior stride)) hk).trans (data k hk)⟩

/-- The next row cannot overwrite a previous one, even for a base
whose addition crosses the word boundary. -/
theorem earlier (base : Word) {width n : Nat} (fit : width * (n + 1) ≤ 2 ^ 64) :
    DisjointRead (base + word (width * n)) width base (width * n) := by
  intro j hj
  rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  rw [Nat.mul_succ] at fit
  have pos : 0 < width := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hj)
  have idx : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have off : (word (width * n)).toNat = width * n := Nat.mod_eq_of_lt (by omega)
  have lt : BitVec.ofNat 64 j < word (width * n) := by
    change (BitVec.ofNat 64 j).toNat < (word (width * n)).toNat
    omega
  rw [BitVec.toNat_sub_of_lt lt, idx, off]
  omega

/-- Copying one whole record and publishing its pointer completes
one more slot without disturbing the earlier records. -/
theorem Prefix.next (done : Prefix source slot table rows stride n m)
    (ptrFit : 8 * (n + 1) ≤ 2 ^ 64) (rowFit : stride * (n + 1) ≤ 2 ^ 64)
    (gap : DisjointRead table (8 * (n + 1)) rows (stride * (n + 1)))
    (copy : Framed m tmp (rows + word (stride * n)) stride)
    (bytes : ∀ k, k < stride →
      tmp (rows + word (stride * n) + word k) = source (slot n + word k))
    (publish : Framed tmp dest (table + word (8 * n)) 8)
    (pointer : readLE dest (table + word (8 * n)) 8 = rows + word (stride * n)) :
    Prefix source slot table rows stride (n + 1) dest := by
  have away := gap.storeField (8 * n) 8 (by rw [Nat.mul_succ])
  have other := gap.flip.storeField (stride * n) stride (by rw [Nat.mul_succ])
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | prev
  · exact ⟨pointer, fun k hk =>
      (publish.byte (away.field _ _ (by rw [Nat.mul_succ])) hk).trans (bytes k hk)⟩
  have a := done.after copy (by simpa using other.field 0 (8 * n) (by rw [Nat.mul_succ]; omega))
    (earlier rows rowFit)
  exact (a.after publish (earlier table ptrFit) (by
    simpa using away.field 0 (stride * n) (by rw [Nat.mul_succ]; omega))) _ prev

end BtcLean.Impl.ISA.Spend.TxCopy
