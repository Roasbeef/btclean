import BtcLean.Script.Spend.CheckContext
import BtcLean.Script.Spend.EcdsaScripts

/-!
  # The CHECKSIG answer over any spend checker

  Every legacy and witness v0 spend with one signature asks the same
  question. The locking template only chooses the script code. This module
  states the question once, for any answers to the checks of a spend.

  Checked claims:
  * `checkSignature` returns this answer under both ECDSA script versions.
  * `OP_CHECKSIG` replaces its two operands with the answer or stops with
    SIG_DER, for any other items below them.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {sc : SpendChecker} {version : SigVersion}
  {code signature key : List UInt8}

/-- One ECDSA signature check in a script whose bytes after the last executed
OP_CODESEPARATOR are `code`. DERSIG stops a nonempty signature that is not
strict DER. Otherwise the check is true or false. -/
def checkSigAnswerBy (flags : Flags) (sc : SpendChecker) (version : SigVersion)
    (code signature key : List UInt8) : Except ScriptError Bool :=
  (checkSignatureEncoding flags signature).map fun _ =>
    sc.checkEcdsa signature key (ecdsaScriptCode version code signature) version

/-- The interpreter's signature check is this answer on its current script
code. It leaves the execution state unchanged. -/
theorem checkSignature_answerBy (c : Context) (s : ExecState)
    (checker : c.checker = sc.signatureChecker none none)
    (ecdsa : c.sigVersion ≠ .tapscript) :
    checkSignature c s signature key =
      (checkSigAnswerBy c.flags sc c.sigVersion (scriptCode c s) signature key).map (·, s) := by
  unfold checkSignature checkSigAnswerBy
  rw [checker]
  cases version : c.sigVersion with
  | tapscript => exact absurd version ecdsa
  | base | witnessV0 =>
    cases checkSignatureEncoding c.flags signature <;> rfl

/-- OP_CHECKSIG pops the key and the signature and pushes the answer. -/
theorem checkSig_answerBy (c : Context) (s : ExecState) {rest : List (List UInt8)}
    (checker : c.checker = sc.signatureChecker none none)
    (ecdsa : c.sigVersion ≠ .tapscript) (stack : s.stack = key :: signature :: rest) :
    checkSig c false s =
      (checkSigAnswerBy c.flags sc c.sigVersion (scriptCode c s) signature key).map
        fun ok => { s with stack := encodeBool ok :: rest } := by
  unfold checkSig
  rw [stack]
  dsimp only
  rw [checkSignature_answerBy c s checker ecdsa]
  cases checkSigAnswerBy c.flags sc c.sigVersion (scriptCode c s) signature key <;> rfl

end BtcLean.Impl.ISA.Spend
