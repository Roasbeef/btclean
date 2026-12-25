import BtcLean.Impl.ISA.RV64.LoopNextCode

/-!
  # The error exits of Step for a P2SH input on RV64

  Step returns an error if the output script did not leave a true item, or if the
  redeem script does not parse.

  Checked claims:
  * In both cases Step closes its frame and returns the error of its callee.
-/

namespace BtcLean.Impl.ISA.RV64.Loop.Stepping

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f back : Word}

/-- Step returned the error of a callee. -/
def Declined (f back : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = back &&& ~~~1 ∧ t.regs 2 = f + 256 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
    t.regs 11 = r 10 ∧ t.mem = m

/-- The output script did not leave a true item. -/
theorem unproven (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) (bad : r 10 ≠ 0)
    (top : r 2 = f) (saved : readLE m f 8 = back) (link : DataAccess p.readable f 8) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 422, r, m⟩ (Declined f back r m) := by
  rv_window image run
  rw [ite_eq_left (by simpa using bad)]
  rv_window image run
  rw [top, saved]
  exact ⟨link, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The redeem script does not parse. -/
theorem unparsed (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) (bad : r 10 ≠ 0)
    (top : r 2 = f) (saved : readLE m f 8 = back) (link : DataAccess p.readable f 8) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 480, r, m⟩ (Declined f back r m) := by
  rv_window image run
  rw [ite_eq_left (by simpa using bad)]
  rv_window image run
  rw [top, saved]
  exact ⟨link, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Loop.Stepping
