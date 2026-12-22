import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureReport

/-!
  # The failed RV64 CHECKSIG operation

  EvalChecksig returns zero on a signature encoding error. EvalScript
  then loads its two empty cursors without writing a replacement error.

  Checked claims:
  * The linked failure branch reaches the reader destructor with zero in s0.
  * This branch leaves the helper's status word and the two operands unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

/-- The failed operation reaches reader cleanup without touching memory. -/
theorem failedCheckSig
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (failed : r 10 = 0)
    (first : readLE m (child sp + 336) 8 = 0) (last : readLE m (child sp + 344) 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7352, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 538 ∧ t.regs 2 = child sp ∧
      t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧ t.regs 8 = 0 ∧
      t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = m) := by
  rv_window mapped ex
  rw [failed, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rw [top, first, last]
  exact ⟨access (by decide), access (by decide), _, .refl, rfl, top, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
