import BtcLean.Impl.ISA.LoopRedeem

/-!
  # P2SH with any rule for the redeem script

  A P2SH input runs its input script and its output script. Then the redeem script
  decides. For a script without a witness program the rule is a run on the items
  below it. For a witness program the witness decides. This module leaves the rule
  for the redeem script open.

  Checked claims:
  * With the plain run as the rule, this is the rule of `Redeemed`.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script

/-- The rule for the stack that the input script left. The output script accepts it,
and `Rule` holds for the script on the top and the items below. -/
def RedeemsBy (Rule : List UInt8 → List (List UInt8) → Prop) (ctx : Context) (pk : List UInt8) :
    List (List UInt8) → Prop
  | [] => False
  | redeem :: rest => Accepted (evalList ctx [pk] (redeem :: rest)) ∧ Rule redeem rest

/-- The rule for all scripts, on the result of the input script. -/
def RedeemedBy (Rule : List UInt8 → List (List UInt8) → Prop) (ctx : Context) (pk : List UInt8) :
    Except ScriptError (List (List UInt8)) → Prop
  | .ok stack => RedeemsBy Rule ctx pk stack
  | .error _ => False

/-- The rule for a redeem script without a witness program. -/
def RunsAlone (ctx : Context) (redeem : List UInt8) (rest : List (List UInt8)) : Prop :=
  Accepted (evalList ctx [redeem] rest)

variable {Rule : List UInt8 → List (List UInt8) → Prop} {ctx : Context} {pk : List UInt8}
  {stack : List (List UInt8)}

/-- The rule needs an output script that accepts. -/
theorem redeemsBy_output (h : RedeemsBy Rule ctx pk stack) :
    Accepted (evalList ctx [pk] stack) := by
  cases stack with
  | nil => exact h.elim
  | cons => exact h.1

/-- This is the rule for a P2SH input without a witness program. -/
theorem redeemedBy_alone (left : Except ScriptError (List (List UInt8))) :
    RedeemedBy (RunsAlone ctx) ctx pk left ↔ Redeemed ctx pk left := by
  rcases left with e | _ | ⟨redeem, rest⟩ <;> exact Iff.rfl

end BtcLean.Impl.ISA.Loop
