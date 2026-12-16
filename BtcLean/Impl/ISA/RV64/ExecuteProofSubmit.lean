import BtcLean.Impl.ISA.RV64.ExecuteProofDigest

/-!
  # The RV64 base verifier calls the cache dispatcher

  Checked claims:
  * The exact receiver supplies the engine and its live cache field.
  * The second argument points at the prepared signature record.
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

variable {ptr : Word}

/-- The dispatcher sees both the actual engine cache and the local
record. Its return link is the first instruction after this JAL. -/
theorem proofSubmit
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (base : r 6 = ptr) (receiver : DataAccess p.readable ptr 8)
    (engine : readLE m ptr 8 = vm) (read : DataAccess p.readable (vm + 88) 8) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase + 196, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckSignatureBase ∧
      t.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 210 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (vm + 88) 8 ∧
      t.regs 11 = r 5 ∧ t.mem = m) := by
  rv_block mapped
  rw [base, engine]
  exact ⟨receiver, read, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
