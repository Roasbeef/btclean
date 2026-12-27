import BtcLean.Impl.ISA.RV64.ProgramSizes
import BtcLean.Impl.ISA.RV64.WitnessStartLayout

/-!
  # verifyWitnessProgram counts the items of a tapscript spend on RV64

  Checked claims:
  * `tapCall`: with at most 1000 items on the main stack the function goes on with the
    call of getStack.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f vm prog : Word} {n : Nat}

/-- After setStack the function counts the items and calls getStack. -/
theorem tapCall (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable f 432) (aligned : f.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = f) (saved : readLE m (f + 392) 8 = vm)
    (program : readLE m (vm + 392) 8 = prog) (some_ : prog ≠ 0)
    (version : readLE m (vm + 384) 8 = 1) (count : readLE m (vm + 296) 8 = word n)
    (few : n ≤ 1000) :
    CheckedArrives p ⟨verify + word 2884, r, m⟩ fun t =>
      t.pc = btcdRV64GetStackBase ∧ t.regs 1 = verify + 1580 ∧ t.regs 2 = f ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m := by
  have small : word n ≤ 1000 := by
    rw [BitVec.le_def, word, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans few
  simp only [BitVec.ofNat_eq_ofNat] at saved program version count
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 :=
    Spend.rvSlot read align fits (by decide) even
  have none_ : ¬ (prog = 0#64) := some_
  change CheckedArrives p ⟨verify + 2884, r, m⟩ _
  rv_window mapped ex
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, saved, program]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    acc 392 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using none_)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, version]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, count]
  refine ⟨acc 296 (by decide) (by decide), ?_⟩
  have same : BitVec.signExtend 64 (BitVec.truncate 32 (word n)) = word n := by
    generalize word n = x at small
    bv_decide
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left (by
    rw [same, decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by omega), value]
    change (n : Int) ≤ 1000
    omega)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

/-- With more than 1,000 items it returns an error. -/
theorem tapExceeds (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable f 432) (aligned : f.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = f) (saved : readLE m (f + 392) 8 = vm)
    (program : readLE m (vm + 392) 8 = prog) (some_ : prog ≠ 0)
    (version : readLE m (vm + 384) 8 = 1) (count : readLE m (vm + 296) 8 = word n)
    (many : 1000 < n) (small : n < 2 ^ 31) :
    CheckedArrives p ⟨verify + word 2884, r, m⟩ fun t =>
      t.pc = verify + word 1508 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have low : word n < 0x80000000 := by
    rw [BitVec.lt_def, value]
    exact small
  simp only [BitVec.ofNat_eq_ofNat] at saved program version count
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 :=
    Spend.rvSlot read align fits (by decide) even
  have none_ : ¬ (prog = 0#64) := some_
  change CheckedArrives p ⟨verify + 2884, r, m⟩ _
  rv_window mapped ex
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, saved, program]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    acc 392 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using none_)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, version]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat, count]
  refine ⟨acc 296 (by decide) (by decide), ?_⟩
  have same : BitVec.signExtend 64 (BitVec.truncate 32 (word n)) = word n := by
    generalize word n = x at low
    bv_decide
  rw [ite_eq_right (by
    rw [same, decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by omega), value]
    change ¬(n : Int) ≤ 1000
    omega)]
  exact ⟨_, .refl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
