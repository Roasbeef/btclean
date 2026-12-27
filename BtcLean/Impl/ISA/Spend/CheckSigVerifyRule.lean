import BtcLean.Impl.ISA.Spend.CheckSigBy
import BtcLean.Impl.ISA.Spend.CheckSigRule

/-!
  # The CHECKSIGVERIFY answer for an arbitrary script code

  Checked claims:
  * `OP_CHECKSIGVERIFY` removes its two operands. It stops with SIG_DER for a
    bad encoding and with CHECKSIGVERIFY for a false answer.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {sc : SpendChecker} {signature key : List UInt8}

/-- OP_CHECKSIGVERIFY pops the key and the signature. A false answer stops the
script. -/
theorem checkSigVerify_answer (c : Context) (s : ExecState) {rest : List (List UInt8)}
    (checker : c.checker = sc.signatureChecker none none)
    (ecdsa : c.sigVersion ≠ .tapscript) (stack : s.stack = key :: signature :: rest) :
    checkSig c true s =
      (checkSigAnswerBy c.flags sc c.sigVersion (scriptCode c s) signature key).bind
        fun ok => if ok then .ok { s with stack := rest } else .error .checkSigVerify := by
  unfold checkSig
  rw [stack]
  dsimp only
  rw [checkSignature_answerBy c s checker ecdsa]
  cases checkSigAnswerBy c.flags sc c.sigVersion (scriptCode c s) signature key with
  | error e => rfl
  | ok bit => cases bit <;> rfl

end BtcLean.Impl.ISA.Spend
