import RattleFirstLength

/-!
  # The indexed second integer length in btcd

  The checker uses the first length to read the second through a
  base, index and displacement. It compares their sum plus six with
  the whole body and examines the first integer tag only on equality.

  Checked claims:
  * A mismatched total selects offset 869 without reading the first tag.
  * Otherwise the tag selects either the error path or the first
    integer content checks at offset 179.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The byte following the second integer tag gives its length. -/
def secondLength (a : Nat) (m : Memory) (r : Nat → Word) : Nat := (m (r 3 + word (a + 5))).toNat

/-- The second length fits in one unsigned byte. -/
theorem secondLength_lt (a : Nat) (m : Memory) (r : Nat → Word) : secondLength a m r < 256 :=
  (m (r 3 + word (a + 5))).isLt

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem total (a b : Nat) :
    word b + (word a + 6) = word (a + b + 6) := by
  rw [word, word, word, BitVec.ofNat_add, BitVec.ofNat_add]
  rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 b)]
  rfl

private theorem indexed (a : Nat) (base : Word) :
    word a + (base + 5) = base + word (a + 5) := by
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm _ base, BitVec.add_assoc]
  rfl

private theorem different (x y : Word) : (!(x == y)) = true ↔ x ≠ y := by simp

private theorem byte_ne (x y : Byte) :
    (!(x.zeroExtend 64 <<< 56 == y.zeroExtend 64 <<< 56)) = true ↔ x ≠ y := by
  rw [different, Ne, Ne, ← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x)]
  simp [BitVec.zeroExtend, Nat.shiftLeft_eq]
  omega

/-- The sum check and first integer tag determine the successor.
Register eight holds the second length and register nine the total. -/
def SecondResult (n a : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  let b := secondLength a m r
  k = (if n = a + b + 6 then 8 else 6) ∧
  t.pc = btcdAMD64CheckSignatureEncodingBase +
    (if n ≠ a + b + 6 then 869 else if m (r 3 + 2) ≠ 2 then 806 else 179) ∧
  t.regs = put (put r 8 (word b)) 9 (word (a + b + 6)) ∧
  t.fsBase = fs ∧ t.mem = m

/-- The machine computes the indexed address from the checked first
length and reads its second length before testing the first tag. -/
theorem signature_second_length {n a : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (first : r 6 = word a) (byte : a < 256)
    (read : UserSpan p.readable (r 3 + word (a + 5)) 1)
    (tag : n = a + secondLength a m r + 6 → UserSpan p.readable (r 3 + 2) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 137, r, f, m, fs⟩
      (SecondResult n a r m fs) := by
  rattle_block mapped
  simp only [zeroAdd, addZero, overwrite_gpr, readByte, first, byte_word]
  rw [indexed]
  refine ⟨read, ?_⟩
  erw [total a (secondLength a m r)]
  have eq : r 1 = word (a + secondLength a m r + 6) ↔ n = a + secondLength a m r + 6 := by
    have bound := secondLength_lt a m r
    rw [size, ← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  by_cases hit : n = a + secondLength a m r + 6
  · rw [ite_eq_right (by rw [different]; exact not_not.mpr (eq.mpr hit))]
    rattle_block mapped
    simp only [zeroAdd, readByte, byte_ne, SecondResult, ite_eq_right (not_not.mpr hit),
      ite_eq_left hit]
    refine ⟨tag hit, ?_⟩
    split <;> exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (by rw [different]; exact eq.not.mpr hit)]
  simp only [SecondResult, ite_eq_left hit, ite_eq_right hit]
  exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

#assert_axioms signature_second_length

end BtcLean.Impl.ISA.X86.Rattle
