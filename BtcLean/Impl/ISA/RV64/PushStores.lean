import BtcLean.Impl.ISA.RV64.PushPair
import BtcLean.Impl.ISA.RV64.Payload

/-!
  # Cursor and slice stores with enabled barriers on RV64

  The tokenizer writes the cursor before the first barrier. It
  reloads the flag after publishing the opcode, length and capacity.

  Checked claims:
  * Direct and length-prefixed pushes reach the first call with the
    updated cursor.
  * After that call the bounds checks succeed and the second call
    receives the computed backing address.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The direct cursor store precedes the enabled opcode reservation. -/
theorem testDirect (r : Nat → Word) (m : Memory)
    (pos n : Nat)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (cursor : r 6 = word pos) (width : r 19 = word (n + 1)) :
    Arrives ⟨btcdRV64NextBase + 236, r, m⟩ (fun t =>
      t.pc = Pair.branch .directOpcode ∧
      t.mem = storeLE 4 m (r 10 + 28) (word (pos + 1 + n)) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 5 = r 5 ∧ t.regs 18 = r 18 ∧ t.regs 20 = r 20) := by
  have addr : btcdRV64NextBase + (242#64 + (0x7d1000 + -0x92)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  have add : word pos + word (n + 1) = word (pos + 1 + n) := by
    rw [word, word, word, ← BitVec.ofNat_add]
    congr 1
    omega
  rv_block mapped
  rw [cursor, width, add]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + n))
    text (by decide) mapped
  rv_block updated
  rw [addr, read.read_store]
  simp only [beq_iff_eq, enabled]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The linked direct slice checks pass and expose the payload pointer
at the enabled data reservation. -/
theorem sizeDirect (r : Nat → Word) (m : Memory) (data : Word)
    (pos size cap n : Nat)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (table : DisjointRead (r 10) 88 (r 5 + 24) 8)
    (reload : readLE m (r 5 + 24) 8 = word (n + 1))
    (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : n ≤ size - (pos + 1))
    (base : r 18 = data + word pos) (space : r 20 = word (cap - pos)) :
    Arrives ⟨btcdRV64NextBase + 270, r, m⟩ (fun t =>
      t.pc = Pair.branch .directData ∧
      t.mem = Pair.header m (r 10) (r 5) n (cap - (pos + 1)) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 6 = (data + word (pos + 1))) := by
  have reloadSafe : readLE (store64 m (r 10 + 40) (r 5)) (r 5 + 24) 8 = word (n + 1) :=
    ((table.storeField 40 8 (by decide)).read_store _ _).trans reload
  rv_block mapped
  have published : Text.Mapped btcdRV64NextBase btcdRV64Next
      (store64 m (r 10 + 40) (r 5)) := mapped_store text (by decide) mapped
  rv_block published
  obtain ⟨upper, lower⟩ := slice_bounds lt fits bound full
  rw [reloadSafe, space, ite_eq_right
    (fun h => Nat.not_lt.mpr upper (of_decide_eq_true h))]
  rv_block published
  change (1 : Word).toNat ≤ (word (n + 1)).toNat at lower
  rw [ite_eq_right (fun h => Nat.not_lt.mpr lower (of_decide_eq_true h))]
  rv_block published
  rw [word_pred]
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  rv_block sized
  rw [space]
  have rem : word (cap - pos) + (-1) = word (cap - (pos + 1)) := by
    rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
    exact word_sub (by omega : 1 ≤ cap - pos)
  rw [rem]
  let op := store64 m (r 10 + 40) (r 5)
  have lengths : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setLengths op (r 10) n (cap - (pos + 1))) := mapped_store text (by decide) sized
  rv_block lengths
  have second : btcdRV64NextBase + (302#64 + (0x7d1000 + -0xce)) = btcdRV64Barrier := by decide
  have off : readLE op btcdRV64Barrier 4 ≠ 0 := by
    unfold op
    erw [(flag.storeField 40 8 (by decide)).read_store]
    exact enabled
  rw [second, read_lengths flag]
  simp only [beq_iff_eq, off]
  have payload : data + word pos + 1 = data + word (pos + 1) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  rw [base, payload]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The prefix cursor store precedes the enabled opcode reservation. -/
theorem testPrefix (r : Nat → Word) (m : Memory)
    (pos k n : Nat)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (cursor : r 6 = word pos) (width : r 19 = -word k) (field : r 21 = word n) :
    Arrives ⟨btcdRV64NextBase + 796, r, m⟩ (fun t =>
      t.pc = Pair.branch .prefixOpcode ∧
      t.mem = storeLE 4 m (r 10 + 28) (word (pos + 1 + k + n)) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 5 = r 5 ∧ t.regs 9 = r 9 ∧ t.regs 18 = r 18 ∧
      t.regs 21 = r 21) := by
  have addr : btcdRV64NextBase + (808#64 + (0x7d1000 + -712)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  have add : word pos + (word n - -word k + 1) = word (pos + 1 + k + n) := by
    have sum (a b : Nat) : word a + word b = word (a + b) := (BitVec.ofNat_add ..).symm
    rw [BitVec.sub_neg, sum, show word (n + k) + 1 = word (n + k + 1) from
      BitVec.ofNat_add_ofNat (n + k) 1, sum]
    congr 1
    omega
  rv_block mapped
  rw [cursor, width, field, add]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + k + n))
    text (by decide) mapped
  rv_block updated
  rw [addr, read.read_store]
  simp only [beq_iff_eq, enabled]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, field⟩

/-- The linked prefix slice checks pass and expose the payload pointer
at the enabled data reservation. -/
theorem sizePrefix (r : Nat → Word) (m : Memory)
    (pos k cap n : Nat)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (limit : cap < 2 ^ 63) (short : n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (field : r 21 = word n) (space : r 18 = word (cap - (pos + 1 + k))) :
    Arrives ⟨btcdRV64NextBase + 836, r, m⟩ (fun t =>
      t.pc = Pair.branch .prefixData ∧
      t.mem = Pair.header m (r 10) (r 5) n (cap - (pos + 1 + k)) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 9 = (r 9)) := by
  rv_block mapped
  have published : Text.Mapped btcdRV64NextBase btcdRV64Next
      (store64 m (r 10 + 40) (r 5)) := mapped_store text (by decide) mapped
  rv_block published
  have upper := payload_capacity full limit
  rw [field, extend_small short, space, ite_eq_right
    (fun h => Nat.not_lt.mpr upper (of_decide_eq_true h))]
  rv_block published
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  rv_block sized
  rw [space]
  let op := store64 m (r 10 + 40) (r 5)
  have lengths : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setLengths op (r 10) n (cap - (pos + 1 + k))) := mapped_store text (by decide) sized
  rv_block lengths
  have second : btcdRV64NextBase + (856#64 + (0x7d1000 + -760)) = btcdRV64Barrier := by decide
  have off : readLE op btcdRV64Barrier 4 ≠ 0 := by
    unfold op
    erw [(flag.storeField 40 8 (by decide)).read_store]
    exact enabled
  rw [second, read_lengths flag]
  simp only [beq_iff_eq, off]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Next
