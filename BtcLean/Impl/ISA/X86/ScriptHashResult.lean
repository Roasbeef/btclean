import BtcLean.Impl.ISA.Spend.SpendStatus
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Script.Spend.VerifyScript

/-!
  # The result of a script hash spend in machine form

  VerifyScript returns a Boolean and stores a status. This module gives both
  for a reference result and names the last part of the reference rule.

  Checked claims:
  * The flags that VerifyScript tests have the values of the reference flags.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script (SpendContext SpendError castToBool)

variable {α : Type} {flags : Script.Flags}

/-- The return value for a reference result. -/
def spendValue : Except SpendError α → Word
  | .ok _ => 1
  | .error _ => 0

/-- The status for a reference result. -/
def spendStatus : Except SpendError α → Word
  | .ok _ => 0
  | .error e => (Spend.spendCode e).zeroExtend 64

/-- The status word has the code of the error, if there is one. -/
def Reported (verdict : Except SpendError α) (status : Word) : Prop :=
  ∀ e, verdict = .error e → status = spendStatus verdict

/-- The top element exists and reads as true. -/
def topTrue : List (List UInt8) → Bool
  | [] => false
  | top :: _ => castToBool top

/-- The rule for a witness that no witness program uses. -/
def witnessRule (flags : Script.Flags) (witness : List (List UInt8)) : Except SpendError Unit :=
  if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok ()

/-- The verdict once the redeem script is known. The rest of the stack is
`rest`. -/
def redeemRule (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (code : List UInt8) (rest : List (List UInt8)) : Except SpendError Unit :=
  match Script.eval flags .base (ctx.signatureChecker none none) 0 code rest with
  | .error e => .error (.script e)
  | .ok stack => if topTrue stack then witnessRule flags witness else .error .evalFalse

/-- The rule for a script hash. The stack after the unlocking script has the
redeem script `code` on top of `rest`. -/
def hashRule (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (sig code : List UInt8) (rest : List (List UInt8)) : Except SpendError Unit :=
  if Script.isPushOnly sig then redeemRule flags ctx witness code rest else .error .sigPushOnly

/-- The three masks that VerifyScript tests for a script hash, and one that
EvalScript tests. -/
theorem flagMasks (flags : Script.Flags) :
    Eval.Consensus.argument flags &&& 1#64 = (if flags.p2sh then 1 else 0) ∧
    Eval.Consensus.argument flags &&& 2048#64 = (if flags.witness then 2048 else 0) ∧
    Eval.Consensus.argument flags &&& 256#64 = 0 ∧
    Eval.Consensus.argument flags &&& 64#64 = 0 := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.X86.ScriptHash
