import BtcLean.Impl.ISA.RV64.ExecuteProofLeave

/-!
  # RV64 BaseSigVerifierVerify and SigVerifierVerify returns

  Checked claims:
  * The two linked returns preserve the verifier bit and the caller memory.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {ra : Word}

/-- The linked BaseSigVerifierVerify epilogue restores its 160-byte frame
and preserves the Boolean returned by its callee. -/
theorem proofLeaveBase
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64BaseSigVerifierVerifyBase + 210, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 160 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64BaseSigVerifierVerifyBase
        btcdRV64BaseSigVerifierVerify.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The linked SigVerifierVerify epilogue restores its 24-byte frame
and preserves the Boolean returned by its callee. -/
theorem proofLeaveWrapper
    (mapped : Mapped btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify m)
    (ex : TextAccess p btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64SigVerifierVerifyBase + 68, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64SigVerifierVerifyBase
        btcdRV64SigVerifierVerify.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
