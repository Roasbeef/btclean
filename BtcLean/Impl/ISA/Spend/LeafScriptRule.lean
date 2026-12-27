import BtcLean.Impl.ISA.Spend.TaprootRule
import BtcLean.Impl.ISA.Spend.WitnessItems
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The rule for a Taproot script path in terms of one script run

  VerifyWitnessProgram checks the control block and the commitment, and it
  runs a tapscript. Before EvalScript a tapscript is scanned for OP_SUCCESS.
  An OP_SUCCESS succeeds at once, and a truncated push fails. A script that
  parses goes on to the limit of 1000 stack items and then to the rule of
  version 0. This module writes the reference rule in this form.

  Checked claims:
  * `tapRule_eq`, `path_eq`, `tapscript_eq`: the rules are the reference functions
    `executeWitnessScript` for tapscripts and `verifyTaprootBy` for a script path.
  * `badOpcode_status`, `stackSize_status`: Core's status words for the new failures are the
    reference codes.
  * `versionsBit`, `successBit`: the two flags for unknown leaves and for OP_SUCCESS are policy
    flags.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.X86 (Eval.Consensus.argument)
open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open BtcLean.Script (OpSuccessScan ScriptError SpendChecker SpendError executeWitnessScript
  tapleafHash tapscriptLeafVersion verifyTaprootBy witnessSerializedSize)
open BtcLean.Script.Taproot (ControlBlock annex? stripAnnex verifyScriptPath)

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
    executeWitnessScript flags .tapscript checker weight code items =
      tapRule code items (Script.eval flags .tapscript checker weight code items) := by
  unfold executeWitnessScript tapRule itemsRule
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

/-- BIP341 for the control block and the script. `run` is the result of the
tapscript. -/
def pathRule (program control script : List UInt8) (run : Except SpendError Unit) :
    Except SpendError Unit :=
  match ControlBlock.parse control with
  | none => .error .taprootWrongControlSize
  | some cb =>
    if !verifyScriptPath program control script then .error .witnessProgramMismatch
    else if cb.leafVersion = tapscriptLeafVersion then run
    else .ok ()

/-- The commitment holds for a leaf with the tapscript version. -/
def Tapscript (program control script : List UInt8) : Prop :=
  (∃ cb, ControlBlock.parse control = some cb ∧ cb.leafVersion = tapscriptLeafVersion) ∧
    verifyScriptPath program control script = true

variable {sc : SpendChecker} {flags : Script.Flags} {witness items : List (List UInt8)}
  {program script control : List UInt8}

/-- The reference rule for a script path. -/
theorem path_eq (shape : stripAnnex witness = items ++ [script, control]) :
    verifyTaprootBy flags sc witness program = pathRule program control script
      (executeWitnessScript flags .tapscript (sc.signatureChecker (annex? witness)
        (some (tapleafHash tapscriptLeafVersion script))) (witnessSerializedSize witness + 50)
        script items.reverse) := by
  unfold verifyTaprootBy pathRule
  rw [shape]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  cases ControlBlock.parse control with
  | none => rfl
  | some cb =>
    dsimp only
    split_ifs with _ version
    · rfl
    · rw [version]
    · rfl

/-- The tapscript `script` run on the stack `items` in the reference. -/
def tapEval (flags : Script.Flags) (sc : SpendChecker) (witness : List (List UInt8))
    (script : List UInt8) (items : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  Script.eval flags .tapscript (sc.signatureChecker (annex? witness)
    (some (tapleafHash tapscriptLeafVersion script))) (witnessSerializedSize witness + 50) script
    items

/-- The reference rule when the commitment holds for a tapscript. -/
theorem tapscript_eq (shape : stripAnnex witness = items ++ [script, control])
    (holds : Tapscript program control script) :
    verifyTaprootBy flags sc witness program =
      tapRule script items.reverse (tapEval flags sc witness script items.reverse) := by
  rw [path_eq shape, tapRule_eq]
  obtain ⟨⟨cb, parsed, version⟩, valid⟩ := holds
  simp only [pathRule, parsed, valid, version, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The flag for unknown leaf versions is a policy flag. -/
theorem versionsBit : Eval.Consensus.argument flags &&& 262144#64 = 0 := by
  have mask := (coreFlagWord_masks flags).2.2.2.2.2.2.2
  rw [Eval.Consensus.argument]
  generalize coreFlagWord flags = w at *
  bv_decide

/-- The flag that discourages OP_SUCCESS is a policy flag. -/
theorem successBit : Eval.Consensus.argument flags &&& 524288#64 = 0 := by
  have mask := (coreFlagWord_masks flags).2.2.2.2.2.2.2
  rw [Eval.Consensus.argument]
  generalize coreFlagWord flags = w at *
  bv_decide

end BtcLean.Impl.ISA.Spend
