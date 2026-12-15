import BtcLean.Impl.ISA.RV64.ExecuteEqualLoop

/-!
  # The byte tail of the RV64 equality helper

  Checked claims:
  * The count test terminates before a read at zero.
  * Each byte iteration either leaves a positive counter after a
    mismatch or advances both pointers and decreases the count.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {a b : Word}

/-- A small positive byte count cannot wrap to zero in a register. -/
theorem equalCount_ne (positive : 0 < n) (small : n < 32) : word n ≠ 0 := by
  apply ne_of_apply_ne BitVec.toNat
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Nat.ne_of_gt positive

/-- Matching a prefix and all bytes of the shifted remainder
is equivalent to matching the whole range. -/
theorem equalRemainder {k : Nat}
    (first : ∀ j : Nat, j < k → m (a + word j) = m (b + word j)) :
    (∀ i : Nat, i < n → m (a + word k + word i) = m (b + word k + word i)) ↔
      ∀ i : Nat, i < k + n → m (a + word i) = m (b + word i) := by
  have plus (x : Word) (i : Nat) : x + word k + word i = x + word (k + i) := by
    rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
  constructor
  · intro h i hi
    by_cases lt : i < k
    · exact first i lt
    have next := h (i - k) (by omega)
    rwa [plus, plus, Nat.add_sub_of_le (by omega)] at next
  · intro h i hi
    rw [plus, plus]
    exact h _ (by omega)

/-- An exhausted comparison reaches the return test without
attempting any further load from either operand. -/
theorem equalEmpty (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (count : r 12 = 0) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 328, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase + 354 ∧ t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  rw [count, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- An actual byte pair controls a branch to the return test on
mismatch or an advance by one byte when the pair agrees. -/
theorem equalOne (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (left : Span p.readable a (n + 1)) (right : Span p.readable b (n + 1))
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word (n + 1)) (small : n < 3) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 328, r, m⟩ (fun t =>
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      ((m a = m b ∧ t.pc = btcdRV64MemEqualBase + 328 ∧
        t.regs 10 = a + 1 ∧ t.regs 11 = b + 1 ∧ t.regs 12 = word n) ∨
       (m a ≠ m b ∧ t.pc = btcdRV64MemEqualBase + 354 ∧ t.regs 12 ≠ 0))) := by
  have pos := equalCount_ne (n := n + 1) (by omega) (by omega)
  have byte : readLE m a 1 = readLE m b 1 ↔ m a = m b := by
    rw [readByte, readByte]
    constructor
    · intro same
      simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
    exact fun same => congrArg _ same
  rv_block mapped
  rw [count, ite_eq_right (by simpa using pos)]
  rv_block mapped
  rw [fst, snd]
  refine ⟨⟨Nat.mod_one _, by simpa using left.field 0 1 (by omega)⟩,
    ⟨Nat.mod_one _, by simpa using right.field 0 1 (by omega)⟩, ?_⟩
  simp only [bne_iff_ne, ne_eq, byte, BitVec.reduceAdd]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, .inr ⟨bad, rfl,
      (show r 12 ≠ 0 from count.symm ▸ pos)⟩⟩
  rename_i same
  rv_block mapped
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, .inl ⟨not_not.mp same, rfl, ?_, ?_, ?_⟩⟩
  · exact congrArg (· + 1) fst
  · exact congrArg (· + 1) snd
  · rw [count, word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _

end BtcLean.Impl.ISA.RV64.Execute
