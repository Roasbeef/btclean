import BtcLean.Impl.ISA.RV64.MultisigBlame
import BtcLean.Impl.ISA.RV64.MultisigSigs

/-!
  # The tests of btcd's RV64 opcodeCheckMultiSig that refuse its operands

  After each callee the opcode looks at the returned error. After PopInt it also
  compares the number with its limits. PopInt returns a number of at most four
  bytes, so the cut to 32 bits keeps it.

  Checked claims:
  * An error of the callee leads to the place that returns it.
  * A number outside its limits leads to a place that makes a script error.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word} {n : Int}

/-- PopInt has failed for the number of keys. -/
theorem total_failed (seat : Seat p sp vm m) (bad : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 72, r, m⟩ (fun t =>
      t = ⟨btcdRV64OpCheckMultiSigBase + 378, r, m⟩) := by
  enter_piece 72 126
  rw [ite_eq_left (by simpa using bad)]
  subst eq
  exact ⟨_, .refl, rfl⟩

/-- nipN has failed for a key. -/
theorem key_failed (seat : Seat p sp vm m) (bad : r 13 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 502, r, m⟩ (fun t =>
      t = ⟨btcdRV64OpCheckMultiSigBase + 654, r, m⟩) := by
  enter_piece 502 72
  rw [ite_eq_left (by simpa using bad)]
  subst eq
  exact ⟨_, .refl, rfl⟩

/-- PopInt has failed for the number of signatures. -/
theorem need_failed (seat : Seat p sp vm m) (bad : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 674, r, m⟩ (fun t =>
      t = ⟨btcdRV64OpCheckMultiSigBase + 906, r, m⟩) := by
  enter_piece 674 50
  rw [ite_eq_left (by simpa using bad)]
  subst eq
  exact ⟨_, .refl, rfl⟩

/-- nipN has failed for a signature. -/
theorem sig_failed (seat : Seat p sp vm m) (bad : r 13 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 964, r, m⟩ (fun t =>
      t = ⟨btcdRV64OpCheckMultiSigBase + 1168, r, m⟩) := by
  enter_piece 964 22
  rw [ite_eq_left (by simpa using bad)]
  subst eq
  exact ⟨_, .refl, rfl⟩

/-- nipN has failed for the extra item. -/
theorem dummy_failed (seat : Seat p sp vm m) (bad : r 13 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1192, r, m⟩ (fun t =>
      t = ⟨btcdRV64OpCheckMultiSigBase + 1378, r, m⟩) := by
  enter_piece 1192 24
  rw [ite_eq_left (by simpa using bad)]
  subst eq
  exact ⟨_, .refl, rfl⟩

/-- A number of 32 bits as a signed word. -/
theorem count_int (small : n.natAbs < 2 ^ 31) : (BitVec.ofInt 64 n).toInt = n := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- It survives the cut to 32 bits. -/
theorem count_sext (small : n.natAbs < 2 ^ 31) :
    ((BitVec.ofInt 64 n).truncate 32).signExtend 64 = BitVec.ofInt 64 n := by
  have int := count_int small
  have low : BitVec.sle (-0x80000000#64) (BitVec.ofInt 64 n) = true := by
    rw [BitVec.sle, int, decide_eq_true_eq]
    change (-2 ^ 31 : Int) ≤ n
    omega
  have high : BitVec.sle (BitVec.ofInt 64 n) 0x7fffffff#64 = true := by
    rw [BitVec.sle, int, decide_eq_true_eq]
    change n ≤ (2 ^ 31 - 1 : Int)
    omega
  generalize BitVec.ofInt 64 n = w at low high
  bv_decide

/-- The number of keys is negative or more than 20. -/
theorem total_refused (seat : Seat p sp vm m) (stack : r 2 = sp) (fine : r 11 = 0)
    (value : r 10 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 31) (bad : n < 0 ∨ 20 < n) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 72, r, m⟩ (fun t =>
      (∃ at_ link, Blames at_ link ∧ t.pc = btcdRV64OpCheckMultiSigBase + at_) ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have int := count_int small
  enter_piece 72 126
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value, count_sext small, int]
  subst eq
  by_cases neg : n < 0
  · rw [ite_eq_left (by simp; omega)]
    exact ⟨_, .refl, ⟨_, _, blame_negative, rfl⟩, stack, rfl, rfl⟩
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  simp only [int]
  rw [ite_eq_left (by simp; omega)]
  exact ⟨_, .refl, ⟨_, _, blame_many, rfl⟩, stack, rfl, rfl⟩

/-- With the keys the script has more than 201 operations. -/
theorem ops_refused {k ops : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 10 = k)
    (fine : r 11 = 0) (few : k.toNat ≤ 20) (self : readLE m (sp + 640) 8 = vm)
    (old : readLE m (vm + 376) 8 = ops) (more : 201 < ops.toNat + k.toNat) (some : ops.toNat ≤ 201)
    (update : DataAccess p.writable (vm + 376) 8) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 202 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = storeLE 8 m (vm + 376) (ops + k)) := by
  have int := few_int few
  enter_piece 72 126
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp)]
  rv_block mapped
  simp only [value, few_sext few, int]
  rw [ite_eq_right (by simp)]
  rv_block mapped
  simp only [int]
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  piece_run [self, old, value, few_sext few]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  refine putCode mapped ex update fun mapped => ?_
  have sum : (ops + k).toNat = ops.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  have wide : (ops + k).toInt = ops.toNat + k.toNat := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), sum]
    rfl
  rv_block mapped
  simp only [wide]
  rw [ite_eq_left (by simp; omega)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- The number of signatures is negative or more than the number of keys. -/
theorem need_refused {k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (fine : r 11 = 0)
    (value : r 10 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 31) (few : k.toNat ≤ 20)
    (keys : readLE m (sp + 232) 8 = k) (bad : n < 0 ∨ (k.toNat : Int) < n) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 674, r, m⟩ (fun t =>
      (∃ at_ link, Blames at_ link ∧ t.pc = btcdRV64OpCheckMultiSigBase + at_) ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have int := count_int small
  have int' := few_int few
  enter_piece 674 50
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value, count_sext small, int]
  by_cases neg : n < 0
  · rw [ite_eq_left (by simp; omega)]
    subst eq
    exact ⟨_, .refl, ⟨_, _, blame_below, rfl⟩, stack, rfl, rfl⟩
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  piece_run [keys]
  simp only [int, int']
  rw [ite_eq_left (by simp; omega)]
  subst eq
  exact ⟨_, .refl, ⟨_, _, blame_more, rfl⟩, stack, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
