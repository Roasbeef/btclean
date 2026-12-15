import BtcLean.Impl.ISA.X86.ExecuteShortByte

/-!
  # The final overlapping word of a scalar comparison

  Checked claims:
  * A matching prefix and the last eight bytes cover all input bytes.
  * The checked tail loads the word ending at the original input end
    even if it overlaps the preceding comparison.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {n : Nat} {a b : Word}


variable {i k : Nat}

/-- At any byte offset, two eight-byte reads are equal exactly
when all eight corresponding bytes are equal. -/
theorem equalWordAt (m : Memory) (a b : Word) (i : Nat) :
    readLE m (a + word i) 8 = readLE m (b + word i) 8 ↔
      ∀ j : Nat, j < 8 → m (a + word (i + j)) = m (b + word (i + j)) := by
  have same := equalLowBytes (m := m) (a := a + word i) (b := b + word i) (n := 8) (by decide)
  simpa only [show 8 * 8 = 64 by decide, BitVec.setWidth_eq, word,
    BitVec.add_assoc, BitVec.ofNat_add] using same

/-- Equality through the current offset and in the final word
implies equality at every byte, including overlap. -/
theorem lastWord (full : 8 ≤ n) (left : i + k = n) (last : k ≤ 8)
    (before : ∀ j : Nat, j < i → m (a + word j) = m (b + word j)) :
    readLE m (a + word (n - 8)) 8 = readLE m (b + word (n - 8)) 8 ↔
      ∀ j : Nat, j < n → m (a + word j) = m (b + word j) := by
  rw [equalWordAt]
  constructor
  · intro tail j hj
    by_cases prior : j < i
    · exact before j prior
    have eq := tail (j - (n - 8)) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at eq
  exact fun all j hj => all _ (by omega)

/-- The last one to eight bytes are compared by loading the
eight-byte word ending at each original end pointer. -/
theorem smallWord (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (left : r 6 = a + word i) (right : r 7 = b + word i) (len : r 3 = word k)
    (lhs : UserSpan p.readable a n) (rhs : UserSpan p.readable b n)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (full : 8 ≤ n) (part : i + k = n)
    (before : ∀ j : Nat, j < i → m (a + word j) = m (b + word j))
    (last : k ≤ 8) :
    RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 224, r, f, m, fs⟩
      (EqualExit m r fs a b n) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size) :=
    Need.some.mpr exec
  have le : (decide ((word k).toNat < (8 : Word).toNat) || word k == (8 : Word)) =
      true := by interval_cases k <;> decide
  have add : word i + (word k + -8) = word (n - 8) := by
    rw [← BitVec.add_assoc, word, word, ← BitVec.ofNat_add, part,
      ← Nat.sub_add_cancel full]
    rw [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_sub_cancel]
    exact BitVec.add_zero _
  x86_block body
  rw [len, ite_eq_left le]
  x86_block body
  simp only [left, right, len, VectorFrame.zeroAdd, BitVec.add_assoc, add, beq_iff_eq,
    lastWord full part last before]
  refine ⟨lhs.field (n - 8) 8 (by omega), rhs.field (n - 8) 8 (by omega), link, user, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [put_apply, show (0 : Nat) ≠ 4 by decide, ite_true, ite_false, equalLow]
  split
  · exact ⟨iff_of_true rfl (by assumption), Or.inr rfl⟩
  exact ⟨iff_of_false (by decide) (by assumption), Or.inl rfl⟩

end BtcLean.Impl.ISA.X86.Execute
