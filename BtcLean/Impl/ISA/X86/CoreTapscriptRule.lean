import BtcLean.Impl.ISA.X86.WitnessScriptVerdict

/-!
  # The reference rule of ExecuteWitnessScript for tapscripts

  Before EvalScript a tapscript is scanned for OP_SUCCESS. An OP_SUCCESS
  succeeds at once, and a truncated push fails. A script that parses goes
  on to the limit of 1000 stack items and then to the rule of version 0.

  Checked claims:
  * The rule is the reference function for the tapscript version.
  * Core's status words for the new failures are the reference codes.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open BtcLean.Impl.ISA.X86.Witness (itemsRule leftRule)
open BtcLean.Script (OpSuccessScan ScriptError SpendError)

/-- The verdict for a tapscript `code` with the stack `items`, for which the
script has `result`. -/
def tapRule (code : List UInt8) (items : List (List UInt8))
    (result : Except ScriptError (List (List UInt8))) : Except SpendError Unit :=
  match OpSuccessScan.scan code with
  | .found => .ok ()
  | .malformed => .error (.script .badOpcode)
  | .exhausted =>
    if 1000 < items.length then .error (.script .stackSize) else itemsRule items result

/-- This is the reference rule for tapscripts. -/
theorem tapRule_eq {flags : Script.Flags} {checker : Script.SignatureChecker} {weight : Int}
    {code : List UInt8} {items : List (List UInt8)} :
    Script.executeWitnessScript flags .tapscript checker weight code items =
      tapRule code items (Script.eval flags .tapscript checker weight code items) := by
  unfold Script.executeWitnessScript tapRule itemsRule
  cases OpSuccessScan.scan code with
  | found => rfl
  | malformed => simp
  | exhausted =>
    simp only [reduceCtorEq, and_false, ↓reduceIte, true_and]
    split
    · rfl
    · split
      · rfl
      · cases Script.eval flags .tapscript checker weight code items with
        | error e => rfl
        | ok stack =>
          match stack with
          | [] => rfl
          | [top] => rfl
          | _ :: _ :: _ => rfl

/-- Core stores 15 for a truncated push. -/
theorem badOpcode_status : spendStatus (.error (.script .badOpcode) : Except SpendError Unit) =
    15#64 := by decide

/-- Core stores 7 for too many stack items. -/
theorem stackSize_status : spendStatus (.error (.script .stackSize) : Except SpendError Unit) =
    7#64 := by decide

end BtcLean.Impl.ISA.X86.CoreTapscript
