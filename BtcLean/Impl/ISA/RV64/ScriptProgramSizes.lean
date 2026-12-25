import BtcLean.Impl.ISA.RV64.ProgramSizes

/-!
  # verifyWitnessProgram checks the sizes of any witness on RV64

  After a script hash the stack has as many items as the witness has below the
  script. The function reads the stack once and compares each length with 520
  in a loop.

  Checked claims:
  * The function calls getStack after setStack.
  * If each item has at most 520 bytes, it returns a nil error for every
    number of items.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm prog link arr : Word}
  {i n : Nat} {size : Nat → Nat}

/-- After setStack the function calls getStack. -/
theorem stackScript (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 392) 8 = vm)
    (program : readLE m (vm + 392) 8 = prog) (some_ : prog ≠ 0)
    (version : readLE m (vm + 384) 8 = 0) :
    CheckedArrives p ⟨verify + 850, r, m⟩ fun t =>
      t.pc = btcdRV64GetStackBase ∧ t.regs 1 = verify + 1580 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m := by
  simp only [BitVec.ofNat_eq_ofNat] at saved program version
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 :=
    Spend.rvSlot read align fits (by decide) even
  have none_ : ¬ (prog = 0#64) := some_
  rv_window mapped ex
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, saved, program]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    acc 392 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using none_)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, version]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [ite_eq_right (by simpa using none_)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, version]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

/-- A small number has the same value as a signed word. -/
private theorem signed (small : n < 2 ^ 63) : (word n).toInt = n := by
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]

/-- From the head of the loop the function checks the items from number `i`
on. -/
theorem sizesLoop (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (list : Span p.readable arr (24 * n)) (listAligned : arr.toNat % 8 = 0) (few : n ≤ 1000)
    (saved : readLE m sp 8 = link) (even : link &&& ~~~1 = link)
    (rows : ∀ j, j < n → readLE m (arr + word (24 * j) + 8) 8 = word (size j))
    (small : ∀ j, j < n → size j ≤ 520) (left : Nat) :
    ∀ (i : Nat) (r : Nat → Word), i + left = n → r 2 = sp → r 11 = word n → r 5 = word i →
      r 10 = arr + word (24 * i) →
      CheckedArrives p ⟨verify + 1604, r, m⟩ fun t =>
        t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.mem = m := by
  induction left with
  | zero =>
    intro i r total top a11 a5 a10
    obtain rfl : i = n := by omega
    rv_window mapped ex
    simp only [a11, a5]
    rw [ite_eq_left (by simp)]
    rv_window mapped ex
    simp only [top, saved]
    have get : DataAccess p.readable sp 8 := by
      have h := Spend.rvSlot (off := 0) (n := 8) frame aligned (by decide) (by decide) (by decide)
      rwa [show sp + 0 = sp from BitVec.add_zero _] at h
    exact ⟨get, even, trivial, trivial⟩
  | succ left ih =>
    intro i r total top a11 a5 a10
    have row := rows i (by omega)
    have access : DataAccess p.readable (arr + word (24 * i) + 8) 8 := by
      refine Spend.rvSlot (n := 8) (list.field (24 * i) 24 (by omega)) ?_ (by decide) (by decide)
        (by decide)
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [BitVec.ofNat_eq_ofNat] at row access
    rv_window mapped ex
    simp only [a11, a5]
    rw [ite_eq_right (by
      simp only [decide_eq_true_eq]
      rw [signed (by omega), signed (by omega)]
      omega)]
    rv_window mapped ex
    simp only [a10, BitVec.ofNat_eq_ofNat, row]
    refine ⟨access, ?_⟩
    rw [ite_eq_left (by
      simp only [decide_eq_true_eq]
      rw [signed (by have := small i (by omega); omega)]
      have := small i (by omega)
      change (size i : Int) ≤ 520
      omega)]
    rv_until mapped ex 1604
    refine ih (i + 1) _ (by omega) top a11 ?_ ?_
    · change r 5 + 1 = _
      rw [a5, word, word, BitVec.ofNat_add]
      rfl
    · change arr + (word (24 * i) + 24) = _
      rw [word, word, show 24 * (i + 1) = 24 * i + 24 by omega, BitVec.ofNat_add]
      rfl

/-- Any number of items of at most 520 bytes passes the check, and the
function returns nil. -/
theorem sizesAll (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (list : Span p.readable arr (24 * n)) (listAligned : arr.toNat % 8 = 0) (few : n ≤ 1000)
    (top : r 2 = sp) (saved : readLE m sp 8 = link) (even : link &&& ~~~1 = link)
    (got : r 10 = arr ∧ r 11 = word n)
    (rows : ∀ j, j < n → readLE m (arr + word (24 * j) + 8) 8 = word (size j))
    (small : ∀ j, j < n → size j ≤ 520) :
    CheckedArrives p ⟨verify + 1580, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.mem = m := by
  rv_until mapped ex 1604
  exact sizesLoop mapped ex frame aligned list listAligned few saved even rows small n 0 _
    (by omega) top got.2 rfl (got.1.trans (BitVec.add_zero _).symm)

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
