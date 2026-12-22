import RattleSignatureLeft

/-!
  # The second integer and its two indexed bounds checks

  The common total already fixes the slice length at the sum of both
  lengths plus six. A nonempty second integer supplies its leading
  byte, and a length above one supplies its following byte as well.
  The explicit bounds checks therefore take their ordinary exits.

  Checked claims:
  * A wrong second tag, empty integer, negative sign or extra zero
    reaches the corresponding error path.
  * The two runtime bounds failures are excluded by the total.
  * Valid encoding reaches the separate policy check at offset 452.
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

/-- The second integer is reached after the first tag, length and
contents. Its first two bytes can affect the final padding test. -/
def RightResult (a b : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  let tag := m (r 3 + word (a + 4))
  let x := m (r 3 + word (a + 6))
  let y := m (r 3 + word (a + 7))
  let u := put r 9 (tag.zeroExtend 64)
  let v := put (put r 9 (word a + 6)) 10 (x.zeroExtend 64)
  let w := put (put (put r 9 (word a + 6)) 10 (word a + 7)) 1 (y.zeroExtend 64)
  if tag.toNat ≠ 2 then IntegerEnd 3 617 u m fs k t
  else if b = 0 then IntegerEnd 5 554 u m fs k t
  else if ¬x.toNat < 128 then IntegerEnd 11 491 v m fs k t
  else if b ≤ 1 then IntegerEnd 14 452 v m fs k t
  else if x.toNat ≠ 0 then IntegerEnd 16 452 v m fs k t
  else if ¬y.toNat < 128 then IntegerEnd 23 452 w m fs k t
  else IntegerEnd 23 389 w m fs k t

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem indexed (a off : Nat) (base : Word) :
    word a + (base + word off) = base + word (a + off) := by
  rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm _ base,
    BitVec.add_assoc]

private theorem inside {a n : Nat} (off : Nat) (limit : n < 2 ^ 63) (lt : a + off < n) :
    ¬(decide ((word n).toNat < (word a + word off).toNat) || word n == word a + word off) = true := by
  have nlt : n < 2 ^ 64 := by omega
  have fit : a + off < 2 ^ 64 := by omega
  simp only [word, ← BitVec.ofNat_add, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nlt, Nat.mod_eq_of_lt fit]
  omega

/-- Given the checked total and input slice, the linked second integer
checks pass both machine bounds tests and reach the exact encoding
or policy branch selected by the tag, sign and padding. -/
theorem signature_right {a b n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63) (total : n = a + b + 6)
    (left : r 6 = word a) (right : r 8 = word b) (byte : b < 256)
    (span : UserSpan p.readable (r 3) n) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 293, r, f, m, fs⟩ (RightResult a b r m fs) := by
  have addr4 : word a + (r 3 + 4) = r 3 + word (a + 4) := indexed a 4 _
  have addr6 : word a + (r 3 + 6) = r 3 + word (a + 6) := indexed a 6 _
  have addr7 : word a + (r 3 + 7) = r 3 + word (a + 7) := indexed a 7 _
  rattle_block mapped
  simp only [zeroAdd, left, addr4, readByte, wrong_tag, RightResult]
  refine ⟨span.field _ 1 (by omega), ?_⟩
  by_cases bad : (m (r 3 + word (a + 4))).toNat ≠ 2
  · simp only [ite_eq_left bad]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right bad]
  rattle_block mapped
  simp only [right, word_zero byte]
  by_cases empty : b = 0
  · simp only [ite_eq_left empty]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right empty]
  rattle_block mapped
  simp only [zeroAdd, size, left, overwrite_gpr]
  erw [ite_eq_right (inside (a := a) 6 small (by omega))]
  rattle_block mapped
  simp only [zeroAdd, left, addr6, readByte, mask_nonzero]
  refine ⟨span.field _ 1 (by omega), ?_⟩
  by_cases neg : ¬(m (r 3 + word (a + 6))).toNat < 128
  · simp only [ite_eq_left neg]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right neg]
  rattle_block mapped
  simp only [right, word_one byte]
  by_cases single : b ≤ 1
  · simp only [ite_eq_left single]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right single]
  rattle_block mapped
  simp only [byte_nonzero]
  by_cases nz : (m (r 3 + word (a + 6))).toNat ≠ 0
  · simp only [ite_eq_left nz]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right nz]
  rattle_block mapped
  simp only [zeroAdd, size, left, overwrite_gpr]
  erw [ite_eq_right (inside (a := a) 7 small (by omega))]
  rattle_block mapped
  simp only [zeroAdd, left, addr7, readByte, mask_nonzero]
  refine ⟨span.field _ 1 (by omega), ?_⟩
  split <;> exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

#assert_axioms signature_right

end BtcLean.Impl.ISA.X86.Rattle
