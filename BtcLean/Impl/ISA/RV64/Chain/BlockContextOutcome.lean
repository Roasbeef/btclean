import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # The answers of btcd's checkBlockContext on RV64

  The function checks the header first. A flag of the caller skips all other rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- What the first word of the error says. The verdict about the header is a code or
nothing. `rule` stands for the other rules, and `kept` is true after an accepted block. -/
inductive BlockContextOutcome (verdict : Option Nat → Prop) (fast : Bool) (rule kept : Prop)
    (error : Word) : Prop
  /-- The header breaks a rule. -/
  | header (code : Nat) (bad : verdict (some code)) (table : error = ruleErrorTable)
  /-- The caller skips the other rules. -/
  | skip (fine : verdict none) (quick : fast = true) (nil : error = 0#64)
  /-- The block meets the rules. -/
  | pass (fine : verdict none) (slow : fast = false) (holds : rule) (new : kept)
    (nil : error = 0#64)
  /-- The block breaks another rule. -/
  | fail (fine : verdict none) (slow : fast = false) (breaks : ¬rule)
    (table : error = ruleErrorTable)

end BtcLean.Impl.ISA.RV64.Chain
