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
open BtcLean.Script (SpendChecker SpendError eval verifyScriptBy verifyLegacyStacks castToBool)

variable {flags : Script.Flags} {sc : SpendChecker} {sig lock hash code : List UInt8}
  {witness stack rest rows : List (List UInt8)} {e : Script.ScriptError}

/-- The unlocking script fails. -/
theorem verify_firstError
    (first : eval flags .base (sc.signatureChecker none none) 0 sig [] = .error e) :
    verifyScriptBy flags sc sig lock witness = .error (.script e) := by
  simp [verifyScriptBy, verifyLegacyStacks, first, bind, Except.bind]

/-- The locking script fails. -/
theorem verify_secondError
    (first : eval flags .base (sc.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (sc.signatureChecker none none) 0 lock stack = .error e) :
    verifyScriptBy flags sc sig lock witness = .error (.script e) := by
  simp [verifyScriptBy, verifyLegacyStacks, first, second, bind, Except.bind]

/-- The first two scripts leave the stack of the unlocking script if the top
is true. -/
theorem legacyStacks_top
    (first : eval flags .base (sc.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (sc.signatureChecker none none) 0 lock stack = .ok rows) :
    verifyLegacyStacks flags (sc.signatureChecker none none) sig lock =
      if topTrue rows then .ok stack else .error .evalFalse := by
  unfold verifyLegacyStacks
  rw [first]
  dsimp only
  rw [second]
  cases rows <;> rfl

/-- The locking script leaves no true top. -/
theorem verify_topFalse
    (first : eval flags .base (sc.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (sc.signatureChecker none none) 0 lock stack = .ok rows)
    (top : topTrue rows = false) :
    verifyScriptBy flags sc sig lock witness = .error .evalFalse := by
  unfold verifyScriptBy
  rw [legacyStacks_top first second, top]
  rfl

/-- The locking script accepts, and the redeem script decides. -/
theorem verify_hash (p2sh : flags.p2sh = true) (bare : Script.witnessProgram? lock = none)
    (yes : Script.isPayToScriptHash lock = true)
    (first : eval flags .base (sc.signatureChecker none none) 0 sig [] = .ok (code :: rest))
    (second : eval flags .base (sc.signatureChecker none none) 0 lock (code :: rest) = .ok rows)
    (top : topTrue rows = true)
    (plain : flags.witness = true → Script.witnessProgram? code = none) :
    verifyScriptBy flags sc sig lock witness = hashRule flags sc witness sig code rest := by
  unfold verifyScriptBy hashRule redeemRule witnessRule
  rw [legacyStacks_top first second, top, bare, p2sh, yes]
  unfold Script.verifyPayToScriptHashBy
  cases push : Script.isPushOnly sig
  · cases on : flags.witness <;> simp [bind, Except.bind]
  cases third : eval flags .base (sc.signatureChecker none none) 0 code rest with
  | error e => cases on : flags.witness <;> simp [bind, Except.bind, third]
  | ok stack =>
    cases stack with
    | nil => cases on : flags.witness <;> simp [bind, Except.bind, topTrue, third]
    | cons a stack =>
      cases truth : castToBool a <;> cases on : flags.witness <;>
        simp_all [bind, Except.bind, topTrue]

/-- The locking script accepts, and it is neither a witness program nor a
script hash. The same holds if the flags do not allow these forms. -/
theorem verify_bare (plain : flags.witness = true → Script.witnessProgram? lock = none)
    (no : flags.p2sh = false ∨ Script.isPayToScriptHash lock = false)
    (first : eval flags .base (sc.signatureChecker none none) 0 sig [] = .ok stack)
    (second : eval flags .base (sc.signatureChecker none none) 0 lock stack = .ok rows)
    (top : topTrue rows = true) :
    verifyScriptBy flags sc sig lock witness = witnessRule flags witness := by
  have skip : (flags.p2sh && Script.isPayToScriptHash lock) = false := by
    rcases no with no | no <;> simp [no]
  unfold verifyScriptBy witnessRule
  rw [legacyStacks_top first second, top, skip]
  cases on : flags.witness
  · simp [bind, Except.bind]
  · simp [plain on, bind, Except.bind]

/-- A script hash output has one form. -/
theorem scriptHash_form (yes : Script.isPayToScriptHash lock = true) :
    ∃ hash : List UInt8, hash.length = 20 ∧ lock = payToScriptHashScript hash := by
  simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at yes
  obtain ⟨⟨⟨size, one⟩, two⟩, last⟩ := yes
  obtain ⟨a, b, tail, rfl⟩ : ∃ a b tail, lock = a :: b :: tail := by
    match lock, size with
    | a :: b :: tail, _ => exact ⟨a, b, tail, rfl⟩
  simp only [List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at size one two last
  subst one two
  obtain ⟨lt, last⟩ := List.getElem?_eq_some_iff.mp last
  refine ⟨tail.take 20, by simp; omega, ?_⟩
  have rest : tail.drop 20 = [0x87] := by
    rw [List.drop_eq_getElem_cons lt, last, List.drop_of_length_le (by omega)]
  exact congrArg (0xa9 :: 0x14 :: ·) (rest ▸ (List.take_append_drop 20 tail).symm)

/-- A script hash output fails on an empty stack. -/
theorem scriptHash_empty (size : hash.length = 20) (rows : List (List UInt8)) :
    eval flags .base (sc.signatureChecker none none) 0 (payToScriptHashScript hash) [] ≠
      .ok rows := by
  have small : (payToScriptHashScript hash).length = 23 := by simp [payToScriptHashScript, size]
  unfold eval Script.evalState
  rw [small]
  change Except.map _ (Script.Interpreter.run _ (0xa9 :: (0x14 :: hash ++ [0x87]))
    (Spend.simpleState [] 0 0 0)) ≠ _
  rw [Spend.run_simple (sc := sc) (Script.Interpreter.Token.read_of_lt (by decide) _)
    (.inr (by decide)) (by decide) (by decide) rfl rfl]
  intro done
  cases done

end BtcLean.Impl.ISA.X86.ScriptHash
