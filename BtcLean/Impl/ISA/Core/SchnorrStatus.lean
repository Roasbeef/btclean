import BtcLean.Impl.ISA.Core.SchnorrVerdict
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The status of a failed Schnorr check

  Core stores the number of a Schnorr error in the status word, and that
  number is the status of the reference error.

  Checked claims:
  * `number_eq`: each error of the Schnorr check has its reference status.
-/

namespace BtcLean.Impl.ISA.Core.SchnorrVerdict

open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The Schnorr check has three errors, and Core numbers them alike. -/
theorem number_eq {ctx : CheckContext} {annex : Option (List UInt8)}
    {ext : Option ScriptPathExtension} {sig key : List UInt8} {e : SpendError}
    (h : ctx.checkSchnorrSignature annex ext sig key = .error e) :
    number e = spendStatus (.error e : Except SpendError Unit) := by
  have three : e = .schnorrSigSize ∨ e = .schnorrSigHashType ∨ e = .schnorrSig := by
    rw [CheckContext.checkSchnorrSignature] at h
    split at h
    · contradiction
    · exact ctx.toSpendContext.checkSchnorrSignature_error annex ext sig key h
  rcases three with rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.Core.SchnorrVerdict
