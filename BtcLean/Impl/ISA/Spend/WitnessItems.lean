import BtcLean.Impl.ISA.Spend.WitnessRules
import BtcLean.Script.Spend.CheckContext

/-!
  # The rule for version 0 programs in terms of one script run

  VerifyWitnessProgram and ExecuteWitnessScript need only the result of the
  script on the items. This module writes the reference rule in this form.
  The first item of a list here is the top of the stack.

  Checked claims:
  * The three rules are the reference functions `executeWitnessScript` and
    `verifyWitnessProgramBy` for version 0.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The verdict once the script has run with `result`. -/
def leftRule : Except ScriptError (List (List UInt8)) → Except SpendError Unit
  | .error e => .error (.script e)
  | .ok [top] => if castToBool top then .ok () else .error .evalFalse
  | .ok _ => .error .cleanStack

/-- No item is too long for a push. Only then the script runs. -/
def ItemsFit (items : List (List UInt8)) : Prop := ∀ item ∈ items, item.length ≤ 520

/-- The verdict for the stack `items`, for which the script has `result`. -/
def itemsRule (items : List (List UInt8)) (result : Except ScriptError (List (List UInt8))) :
    Except SpendError Unit :=
  if items.any (fun item => 520 < item.length) then .error (.script .pushSize) else leftRule result

/-- The verdict for a key hash. The stack `items` has the result
`result`. -/
def keyRule (items : List (List UInt8)) (result : Except ScriptError (List (List UInt8))) :
    Except SpendError Unit :=
  if items.length = 2 then itemsRule items result else .error .witnessProgramMismatch

/-- The verdict for a script hash. The first of `items` is the script, and
the others have the result `result` under it. -/
def scriptRule (hash : List UInt8) (items : List (List UInt8))
    (result : Except ScriptError (List (List UInt8))) : Except SpendError Unit :=
  match items with
  | [] => .error .witnessProgramWitnessEmpty
  | code :: items =>
    if Sha256.sha256 code = hash then itemsRule items result else .error .witnessProgramMismatch

/-- The result of the script on the witness items below it. -/
def witnessResult (flags : Script.Flags) (sc : SpendChecker) :
    List (List UInt8) → Except Script.ScriptError (List (List UInt8))
  | [] => .ok []
  | code :: rest => Script.eval flags .witnessV0 (sc.signatureChecker none none) 0 code rest

variable {flags : Script.Flags} {sc : SpendChecker} {program code : List UInt8}
  {witness items : List (List UInt8)} {wrapped : Bool}

/-- This is the reference rule for version 0. -/
theorem itemsRule_eq {checker : Script.SignatureChecker} {weight : Int} :
    Script.executeWitnessScript flags .witnessV0 checker weight code items =
      itemsRule items (Script.eval flags .witnessV0 checker weight code items) := by
  simp only [Script.executeWitnessScript, itemsRule, reduceCtorEq, false_and, ↓reduceIte]
  split
  · rfl
  · cases Script.eval flags .witnessV0 checker weight code items with
    | error e => rfl
    | ok stack =>
      match stack with
      | [] => rfl
      | [top] => rfl
      | _ :: _ :: _ => rfl

/-- The rule for a program of 20 bytes. -/
theorem keyRule_eq (size : program.length = 20) :
    verifyWitnessProgramBy flags sc witness 0 program wrapped =
      keyRule witness.reverse (Script.eval flags .witnessV0 (sc.signatureChecker none none) 0
        (payToWitnessKeyHashScript program) witness.reverse) := by
  rw [verifyWitnessProgramBy, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left size, keyRule,
    List.length_reverse, itemsRule_eq]

/-- The rule for a program of 32 bytes. -/
theorem scriptRule_eq (size : program.length = 32) :
    verifyWitnessProgramBy flags sc witness 0 program wrapped =
      scriptRule program witness.reverse (witnessResult flags sc witness.reverse) := by
  rw [verifyWitnessProgramBy, ite_eq_left rfl, ite_eq_left size]
  rcases List.eq_nil_or_concat witness with rfl | ⟨init, code, rfl⟩
  · rfl
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat, List.reverse_append, List.reverse_singleton,
      List.singleton_append, scriptRule, witnessResult, itemsRule_eq]

end BtcLean.Impl.ISA.Spend
