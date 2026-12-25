import BtcLean.Impl.ISA.RV64.ProgramVerify

/-!
  # verifyWitnessProgram checks the sizes of the witness on RV64

  After setStack the function copies the stack with getStack and compares the
  length of each item with 520.

  Checked claims:
  * For a program of version zero, the function calls getStack.
  * If both items have at most 520 bytes, it returns a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm prog link arr : Word}
  {a b : Nat}

/-- After setStack the function calls getStack. -/
theorem stackCall (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 392) 8 = vm)
    (program : readLE m (vm + 392) 8 = prog) (some_ : prog ≠ 0)
    (version : readLE m (vm + 384) 8 = 0) :
    CheckedArrives p ⟨verify + 286, r, m⟩ fun t =>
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

/-- Two items of at most 520 bytes pass the check, and the function returns
nil. -/
theorem sizesPass (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (list : Span p.readable arr 48) (listAligned : arr.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m sp 8 = link) (even : link &&& ~~~1 = link)
    (got : r 10 = arr ∧ r 11 = 2)
    (first : readLE m (arr + 8) 8 = word a) (second : readLE m (arr + 32) 8 = word b)
    (small : a ≤ 520 ∧ b ≤ 520) :
    CheckedArrives p ⟨verify + 1580, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.mem = m := by
  obtain ⟨a10, a11⟩ := got
  simp only [BitVec.ofNat_eq_ofNat] at first second
  have pass {n : Nat} (le : n ≤ 520) : (word n).toInt ≤ (520#64).toInt := by
    have small : (word n).toNat = n := by
      rw [word, BitVec.toNat_ofNat]
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [small]; omega), small]
    change (n : Int) ≤ 520
    omega
  have acc (off : Word) (fits : off.toNat + 8 ≤ 48) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (arr + off) 8 :=
    Spend.rvSlot list listAligned fits (by decide) even
  rv_window mapped ex
  rv_window mapped ex
  simp only [a11]
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [a10, BitVec.ofNat_eq_ofNat, first]
  refine ⟨acc 8 (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using pass small.1)]
  rv_window mapped ex
  simp only [a11]
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, second]
  refine ⟨acc 32 (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using pass small.2)]
  rv_window mapped ex
  simp only [a11]
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  simp only [top, saved]
  have get : DataAccess p.readable sp 8 := by
    have h := Spend.rvSlot (off := 0) (n := 8) frame aligned (by decide) (by decide) (by decide)
    rwa [show sp + 0 = sp from BitVec.add_zero _] at h
  exact ⟨get, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
