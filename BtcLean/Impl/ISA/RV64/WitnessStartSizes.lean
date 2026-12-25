import BtcLean.Impl.ISA.RV64.ProgramSizes
import BtcLean.Impl.ISA.RV64.ScriptProgramSizes
import BtcLean.Impl.ISA.RV64.WitnessStartLayout

/-!
  # verifyWitnessProgram checks the sizes of the witness items on RV64

  After setStack the function calls getStack and looks at each header. An item
  may have at most 520 bytes.

  Checked claims:
  * Both copies of the list code go on with the call of getStack.
  * The function comes to the way out with nil if no item is too long. Otherwise
    it comes to the error of a long item.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm prog arr : Word}
  {n : Nat} {size : Nat → Nat} {q : ListSite}

/-- After setStack the function calls getStack. -/
theorem asksItems (which : q = keySite ∨ q = hashSite)
    (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 432) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 392) 8 = vm)
    (program : readLE m (vm + 392) 8 = prog) (some_ : prog ≠ 0)
    (version : readLE m (vm + 384) 8 = 0) :
    CheckedArrives p ⟨verify + word q.done, r, m⟩ fun t =>
      t.pc = btcdRV64GetStackBase ∧ t.regs 1 = verify + 1580 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m := by
  have less : Span p.readable sp 424 := by simpa using frame.field 0 424 (by decide)
  rcases which with rfl | rfl
  · exact WitnessKeyHash.stackCall mapped ex less aligned read align top saved program some_ version
  · exact WitnessScriptHash.stackScript mapped ex less aligned read align top saved program some_
      version

/-- A small number has the same value as a signed word. -/
private theorem signed (small : n < 2 ^ 63) : (word n).toInt = n := by
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]

/-- The result of the check for `n` items. -/
def Measured (n : Nat) (size : Nat → Nat) (sp g : Word) (m : Memory) (t : State) : Prop :=
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.mem = m ∧
    (t.pc = verify + word 1674 ∧ (∀ j < n, size j ≤ 520) ∨
      t.pc = verify + word 1622 ∧ ∃ j < n, 520 < size j)

/-- From the head of the loop the function checks the items from number `i`
on. -/
theorem measures_from (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (list : Span p.readable arr (24 * n)) (listAligned : arr.toNat % 8 = 0) (few : n < 2 ^ 31)
    (rows : ∀ j, j < n → readLE m (arr + word (24 * j) + 8) 8 = word (size j))
    (bound : ∀ j, j < n → size j < 2 ^ 63) (left : Nat) :
    ∀ (i : Nat) (r : Nat → Word), i + left = n → (∀ j < i, size j ≤ 520) → r 2 = sp →
      r 11 = word n → r 5 = word i → r 10 = arr + word (24 * i) →
      CheckedArrives p ⟨verify + 1604, r, m⟩ (Measured n size sp (r 27) m) := by
  induction left with
  | zero =>
    intro i r total old top a11 a5 a10
    obtain rfl : i = n := by omega
    rv_window mapped ex
    simp only [a11, a5]
    rw [ite_eq_left (by simp)]
    exact ⟨_, .refl, top, rfl, rfl, .inl ⟨rfl, old⟩⟩
  | succ left ih =>
    intro i r total old top a11 a5 a10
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
    by_cases small : size i ≤ 520
    · rw [ite_eq_left (by
        simp only [decide_eq_true_eq]
        rw [signed (bound i (by omega))]
        change (size i : Int) ≤ 520
        omega)]
      rv_until mapped ex 1604
      refine ih (i + 1) _ (by omega) (fun j lt => ?_) top a11 ?_ ?_
      · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact old j lt
        · exact small
      · change r 5 + 1 = _
        rw [a5, word, word, BitVec.ofNat_add]
        rfl
      · change arr + (word (24 * i) + 24) = _
        rw [word, word, show 24 * (i + 1) = 24 * i + 24 by omega, BitVec.ofNat_add]
        rfl
    · rw [ite_eq_right (by
        simp only [decide_eq_true_eq]
        rw [signed (bound i (by omega))]
        change ¬(size i : Int) ≤ 520
        omega)]
      exact ⟨_, .refl, top, rfl, rfl, .inr ⟨rfl, i, by omega, by omega⟩⟩

/-- After getStack the function checks all items. -/
theorem measures (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (list : Span p.readable arr (24 * n)) (listAligned : arr.toNat % 8 = 0) (few : n < 2 ^ 31)
    (top : r 2 = sp) (got : r 10 = arr ∧ r 11 = word n)
    (rows : ∀ j, j < n → readLE m (arr + word (24 * j) + 8) 8 = word (size j))
    (bound : ∀ j, j < n → size j < 2 ^ 63) :
    CheckedArrives p ⟨verify + word 1580, r, m⟩ (Measured n size sp (r 27) m) := by
  change CheckedArrives p ⟨verify + 1580, r, m⟩ _
  rv_until mapped ex 1604
  exact measures_from mapped ex list listAligned few rows bound n 0 _ (by omega)
    (fun _ no => absurd no (Nat.not_lt_zero _)) top got.2 rfl
    (got.1.trans (BitVec.add_zero _).symm)

end BtcLean.Impl.ISA.RV64.WitnessStart
