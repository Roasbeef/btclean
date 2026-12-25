import BtcLean.Impl.ISA.LoopList
import BtcLean.Script.Spend.VerifyScript

/-!
  # The verdict on a list of scripts

  btcd's engine runs a list of scripts and looks at the stack of the last one.
  This module does not depend on the architecture.

  Checked claims:
  * For an input script and an output script the verdict is the one of
    `verifyLegacy`, the rule before P2SH and SegWit.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (Context ScriptError Flags SignatureChecker castToBool evalState eval
  verifyLegacy verifyLegacyStacks)
open BtcLean.Script.Interpreter (run)

/-- The rule for the final stack: the top item is true, and with `clean` it is
the only one. -/
def TopTrue (clean : Bool) : List (List UInt8) → Prop
  | [] => False
  | x :: rest => castToBool x = true ∧ (clean = true → rest = [])

/-- The rule accepts: the scripts ran, and the top of the stack is true. -/
def Accepted : Except ScriptError (List (List UInt8)) → Prop
  | .ok stack => TopTrue false stack
  | .error _ => False

variable {flags : Flags} {checker : SignatureChecker} {sig pk script : List UInt8}
  {stack : List (List UInt8)}

/-- A script of at most 10000 bytes runs under the rule of the loop. -/
theorem eval_run (size : script.length ≤ 10000) (some : List UInt8) :
    eval flags .base checker 0 script stack =
      (run { (⟨flags, .base, checker, some⟩ : Context) with script := script } script
        (.initial stack 0)).map (·.stack) := by
  unfold eval evalState
  rw [ite_eq_right (by simpa using fun _ => size)]

/-- Two scripts, as a spend before P2SH runs them. -/
theorem accepted_legacy (one : sig.length ≤ 10000) (two : pk.length ≤ 10000)
    (some : List UInt8) :
    Accepted (evalList ⟨flags, .base, checker, some⟩ [sig, pk] []) ↔
      verifyLegacy flags checker sig pk = .ok () := by
  unfold verifyLegacy verifyLegacyStacks
  rw [eval_run one some, evalList]
  cases run { (⟨flags, .base, checker, some⟩ : Context) with script := sig } sig
      (.initial [] 0) with
  | error e => exact ⟨False.elim, nofun⟩
  | ok st =>
    dsimp only [Except.map]
    rw [eval_run two some, evalList]
    cases run { (⟨flags, .base, checker, some⟩ : Context) with script := pk } pk
        (.initial st.stack 0) with
    | error e => exact ⟨False.elim, nofun⟩
    | ok st =>
      dsimp only [Except.map, evalList, Accepted]
      cases st.stack with
      | nil => exact ⟨False.elim, nofun⟩
      | cons x rest =>
        dsimp only [TopTrue]
        cases castToBool x <;> simp

end BtcLean.Impl.ISA.Loop
