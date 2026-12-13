import BtcLean.Impl.ISA.X86.PushPair
import BtcLean.Impl.ISA.X86.Payload

/-!
  # Cursor and slice stores with enabled barriers on x86-64

  The tokenizer writes the cursor before the first barrier. It
  reloads the flag after publishing the opcode, length and capacity.

  Checked claims:
  * Direct and length-prefixed pushes reach the first call with the
    updated cursor.
  * After that call the bounds checks succeed and the second call
    receives the computed backing address.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem narrow (n : Nat) (h : n < 2 ^ 32) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.truncate, BitVec.zeroExtend]
  omega

/-- The direct cursor store precedes the enabled opcode reservation. -/
theorem testDirect (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (pos n : Nat) (short : pos + 1 + n < 2 ^ 31)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (cursor : r 13 = ((word pos).truncate 32).zeroExtend 64) (len : r 6 = word (n + 1)) :
    Arrives ⟨btcdAMD64NextBase + 211, r, f, m, fs⟩ (fun t =>
      t.pc = Pair.branch .directOpcode ∧
      t.mem = storeLE 4 m (r 0 + 28) (word (pos + 1 + n)) ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧
      t.regs 7 = r 7 ∧ t.regs 1 = r 1 ∧ t.regs 8 = r 8 ∧
      t.regs 9 = r 9 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have add : word (n + 1) + word pos = word (pos + 1 + n) := by
    rw [word, word, word, ← BitVec.ofNat_add]
    congr 1
    omega
  x86_block mapped
  simp only [zeroAdd, cursor, len, narrow pos (by omega), add, narrow (pos + 1 + n) (by omega)]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + n))
    text (by decide) mapped
  x86_block updated
  have addr : btcdAMD64NextBase + (217#64 + (7#64 + 0x835fd0)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  rw [addr, read.read_store, readFour,
    show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl]
  simp only [beq_iff_eq, enabled]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The linked direct slice checks pass and expose the payload pointer
at the enabled data reservation. -/
theorem sizeDirect (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (pos size cap n : Nat)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (table : DisjointRead (r 0) 88 (r 7 + 24) 8)
    (reload : readLE m (r 7 + 24) 8 = word (n + 1))
    (ptr : r 3 + r 2 = r 7)
    (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : n ≤ size - (pos + 1))
    (base : r 1 = data) (index : r 8 = word pos) (space : r 9 = word (cap - pos)) :
    Arrives ⟨btcdAMD64NextBase + 242, r, f, m, fs⟩ (fun t =>
      t.pc = Pair.branch .directData ∧
      t.mem = Pair.header m (r 0) (r 7) n (cap - (pos + 1)) ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧
      t.regs 1 = (data + word (pos + 1)) ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have reloadSafe : readLE (store64 m (r 0 + 40) (r 7)) (r 7 + 24) 8 = word (n + 1) :=
    ((table.storeField 40 8 (by decide)).read_store _ _).trans reload
  x86_block mapped
  simp only [zeroAdd]
  have published : Mapped btcdAMD64NextBase btcdAMD64Next
      (store64 m (r 0 + 40) (r 7)) := mapped_store text (by decide) mapped
  x86_block published
  obtain ⟨upper, lower⟩ := slice_bounds lt fits bound full
  have address : r 3 + (r 2 + 24) = r 7 + 24 := by rw [← BitVec.add_assoc, ptr]
  simp only [zeroAdd, address, reloadSafe, space]
  have pass : (decide ((word (n + 1)).toNat < (word (cap - pos)).toNat) ||
      word (n + 1) == word (cap - pos)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact (Nat.lt_or_eq_of_le upper).imp_right BitVec.eq_of_toNat_eq
  rw [pass, ite_eq_right (by decide)]
  x86_block published
  change (1 : Word).toNat ≤ (word (n + 1)).toNat at lower
  rw [ite_eq_right (fun h => Nat.not_lt.mpr lower (of_decide_eq_true h))]
  x86_block published
  have pred : word (n + 1) - 1 = word n := by
    rw [← BitVec.add_neg_eq_sub, word_pred]
  simp only [zeroAdd, pred]
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  x86_block sized
  have rem : word (cap - pos) + (-1) = word (cap - (pos + 1)) := by
    rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
    exact word_sub (by omega : 1 ≤ cap - pos)
  simp only [zeroAdd, space, rem]
  let op := store64 m (r 0 + 40) (r 7)
  have lengths : Mapped btcdAMD64NextBase btcdAMD64Next
      (setLengths op (r 0) n (cap - (pos + 1))) := mapped_store text (by decide) sized
  x86_block lengths
  have second : btcdAMD64NextBase + (290#64 + (4#64 + (4#64 + (7#64 + 0x835f7f)))) =
      btcdAMD64Barrier := by decide
  have off : readLE op btcdAMD64Barrier 4 ≠ 0 := by
    unfold op
    erw [(flag.storeField 40 8 (by decide)).read_store]
    exact enabled
  rw [second, read_lengths flag, readFour,
    show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl]
  simp only [beq_iff_eq, off]
  simp only [zeroAdd, addZero, base, index]
  rw [show word pos + 1 = word (pos + 1) from BitVec.ofNat_add_ofNat pos 1]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The prefix cursor store precedes the enabled opcode reservation. -/
theorem testPrefix (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (pos k n : Nat) (short : pos + 1 + k + n < 2 ^ 31)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (cursor : r 13 = ((word pos).truncate 32).zeroExtend 64)
    (width : r 6 = word k) (field : r 15 = word n) :
    Arrives ⟨btcdAMD64NextBase + 839, r, f, m, fs⟩ (fun t =>
      t.pc = Pair.branch .prefixOpcode ∧
      t.mem = storeLE 4 m (r 0 + 28) (word (pos + 1 + k + n)) ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧
      t.regs 1 = r 1 ∧ t.regs 8 = r 8 ∧ t.regs 15 = r 15 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have add (a b : Nat) : word a + word b = word (a + b) := (BitVec.ofNat_add ..).symm
  x86_block mapped
  simp only [zeroAdd, cursor, field, width, narrow pos (by omega), add n k, addZero,
    narrow (n + k) (by omega), add (n + k) pos, narrow (n + k + pos) (by omega)]
  have next : word (n + k + pos) + 1 = word (pos + 1 + k + n) := by
    rw [show pos + 1 + k + n = n + k + pos + 1 by omega]
    exact BitVec.ofNat_add_ofNat _ _
  rw [next, narrow _ (by omega : pos + 1 + k + n < 2 ^ 32)]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + k + n))
    text (by decide) mapped
  x86_block updated
  have addr : btcdAMD64NextBase + (853#64 + (7#64 + 0x835d54)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  rw [addr, read.read_store, readFour,
    show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ite_eq_left enabled]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, field, rfl, rfl⟩

/-- The linked prefix slice checks pass and expose the payload pointer
at the enabled data reservation. -/
theorem sizePrefix (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (pos k cap n : Nat)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (limit : cap < 2 ^ 63) (short : n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (field : r 15 = word n) (space : r 8 = word (cap - (pos + 1 + k))) :
    Arrives ⟨btcdAMD64NextBase + 890, r, f, m, fs⟩ (fun t =>
      t.pc = Pair.branch .prefixData ∧
      t.mem = Pair.header m (r 0) (r 3) n (cap - (pos + 1 + k)) ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧
      t.regs 1 = (r 1) ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  x86_block mapped
  simp only [zeroAdd]
  have published : Mapped btcdAMD64NextBase btcdAMD64Next
      (store64 m (r 0 + 40) (r 3)) := mapped_store text (by decide) mapped
  x86_block published
  have upper := payload_capacity full limit
  have pass : (decide ((word n).toNat < (word (cap - (pos + 1 + k))).toNat) ||
      word n == word (cap - (pos + 1 + k))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact (Nat.lt_or_eq_of_le upper).imp_right BitVec.eq_of_toNat_eq
  rw [space, field, extend_small short, pass, ite_eq_right (by decide)]
  x86_block published
  simp only [zeroAdd]
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  x86_block sized
  simp only [zeroAdd, space]
  let op := store64 m (r 0 + 40) (r 3)
  have lengths : Mapped btcdAMD64NextBase btcdAMD64Next
      (setLengths op (r 0) n (cap - (pos + 1 + k))) := mapped_store text (by decide) sized
  x86_block lengths
  have second : btcdAMD64NextBase + (914#64 + (7#64 + 0x835d17)) = btcdAMD64Barrier := by decide
  have off : readLE op btcdAMD64Barrier 4 ≠ 0 := by
    unfold op
    erw [(flag.storeField 40 8 (by decide)).read_store]
    exact enabled
  rw [second, read_lengths flag, readFour,
    show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl]
  simp only [beq_iff_eq, off]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Next
