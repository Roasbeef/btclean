import BtcLean.Impl.ISA.Spend.SimpleLength
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The reference rule for a script hash in steps

  VerifyScript runs the unlocking script, the locking script and the redeem
  script in turn. Each step can end the call.

  Checked claims:
  * After every step the reference verdict follows from the result of that
    step, or from the steps that remain.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.ISA.Spend (payToScriptHashScript)
open BtcLean.Script (SpendContext SpendError eval verifyScript verifyLegacyStacks castToBool)

variable {flags : Script.Flags} {ctx : SpendContext} {sig lock hash code : List UInt8}
  {witness stack rest rows : List (List UInt8)} {e : Script.ScriptError}

/-- What the proof needs to know about a redeem script that the locking
script accepts. It is not empty, it has at most `n` simple tokens, and it is
not a witness program while the witness rules are active. -/
def Redeemable (flags : Script.Flags) (ctx : SpendContext) (sig lock : List UInt8) (n : Nat) :
    Prop :=
  ∀ code rest, verifyLegacyStacks flags (ctx.signatureChecker none none) sig lock =
      .ok (code :: rest) →
    code ≠ [] ∧ Spend.SimpleScript n code ∧
      (flags.witness = true → Script.witnessProgram? code = none)

/-- The unlocking script fails. -/
theorem verify_firstError
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .error e) :
    verifyScript flags ctx sig lock witness = .error (.script e) := by
  simp [verifyScript, verifyLegacyStacks, first, bind, Except.bind]

/-- The locking script fails. -/
theorem verify_secondError
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (ctx.signatureChecker none none) 0 lock stack = .error e) :
    verifyScript flags ctx sig lock witness = .error (.script e) := by
  simp [verifyScript, verifyLegacyStacks, first, second, bind, Except.bind]

/-- The first two scripts leave the stack of the unlocking script if the top
is true. -/
theorem legacyStacks_top
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (ctx.signatureChecker none none) 0 lock stack = .ok rows) :
    verifyLegacyStacks flags (ctx.signatureChecker none none) sig lock =
      if topTrue rows then .ok stack else .error .evalFalse := by
  unfold verifyLegacyStacks
  rw [first]
  dsimp only
  rw [second]
  cases rows <;> rfl

/-- The locking script leaves no true top. -/
theorem verify_topFalse
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (ctx.signatureChecker none none) 0 lock stack = .ok rows)
    (top : topTrue rows = false) :
    verifyScript flags ctx sig lock witness = .error .evalFalse := by
  unfold verifyScript
  rw [legacyStacks_top first second, top]
  rfl

/-- The locking script accepts, and the redeem script decides. -/
theorem verify_hash (p2sh : flags.p2sh = true) (bare : Script.witnessProgram? lock = none)
    (yes : Script.isPayToScriptHash lock = true)
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok (code :: rest))
    (second : eval flags .base (ctx.signatureChecker none none) 0 lock (code :: rest) = .ok rows)
    (top : topTrue rows = true)
    (plain : flags.witness = true → Script.witnessProgram? code = none) :
    verifyScript flags ctx sig lock witness = hashRule flags ctx witness sig code rest := by
  unfold verifyScript hashRule redeemRule witnessRule
  rw [legacyStacks_top first second, top, bare, p2sh, yes]
  unfold Script.verifyPayToScriptHash
  cases push : Script.isPushOnly sig
  · cases on : flags.witness <;> simp [bind, Except.bind]
  cases third : eval flags .base (ctx.signatureChecker none none) 0 code rest with
  | error e => cases on : flags.witness <;> simp [bind, Except.bind, third]
  | ok stack =>
    cases stack with
    | nil => cases on : flags.witness <;> simp [bind, Except.bind, topTrue, third]
    | cons a stack =>
      cases truth : castToBool a <;> cases on : flags.witness <;>
        simp_all [bind, Except.bind, topTrue]

/-- A script hash output fails on an empty stack. -/
theorem scriptHash_empty (size : hash.length = 20) (rows : List (List UInt8)) :
    eval flags .base (ctx.signatureChecker none none) 0 (payToScriptHashScript hash) [] ≠
      .ok rows := by
  have small : (payToScriptHashScript hash).length = 23 := by simp [payToScriptHashScript, size]
  unfold eval Script.evalState
  rw [small]
  change Except.map _ (Script.Interpreter.run _ (0xa9 :: (0x14 :: hash ++ [0x87]))
    (Spend.simpleState [] 0 0 0)) ≠ _
  rw [Spend.run_simple (ctx := ctx) (Script.Interpreter.Token.read_of_lt (by decide) _)
    (.inr (by decide)) (by decide) (by decide) rfl rfl]
  intro done
  cases done

end BtcLean.Impl.ISA.X86.ScriptHash
