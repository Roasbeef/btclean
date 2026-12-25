import BtcLean.Impl.ISA.Core.SchnorrVerdict
import BtcLean.Impl.ISA.Spend.StatusCode
import BtcLean.Impl.ISA.X86.TapCheckSigRun

/-!
  # The reference answer of a tapscript signature check

  The helper on x86-64 decides the budget and the key type itself and leaves
  the signature to the Schnorr check of the checker. This module splits the
  reference `checkSignature` in the same way.

  Checked claims:
  * `answer_error`, `answer_ok`: without the Schnorr check the reference has
    the answer of the helper, with the same status.
  * `tails_answer`: otherwise it has the verdict of the Schnorr check.
  * `number_status`: the status of a failed Schnorr check is the one of the
    reference.
-/

namespace BtcLean.Impl.ISA.X86.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState ScriptError SpendContext SpendError)
open BtcLean.Script.Interpreter (checkSignature codeSeparatorPosition)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {c : Context} {s : ExecState} {sig key : List UInt8} {ctx : SpendContext}
  {annex : Option (List UInt8)} {leaf : Hash256}

/-- The budget after the check. -/
def budgetAfter (sig : List UInt8) (weight : Int) : Int := if sig = [] then weight else weight - 50

/-- An error of the helper is the error of the reference. -/
theorem answer_error {n : Word} (tap : c.sigVersion = .tapscript)
    (no : ¬Tails sig key s.validationWeight) (eq : answer sig key s.validationWeight = .error n) :
    ∃ e, checkSignature c s sig key = .error e ∧ word (Spend.statusCode e).toNat = n := by
  unfold answer at eq
  unfold checkSignature
  rw [tap]
  by_cases big : sig ≠ [] ∧ s.validationWeight < 50
  · rw [ite_eq_left big] at eq
    cases eq
    refine ⟨.tapscriptValidationWeight, ?_, rfl⟩
    have : sig.isEmpty = false := by simpa using big.1
    simp only [this, Bool.not_false, ite_true, Bool.true_and, decide_eq_true_eq]
    exact ite_eq_left (by omega)
  · rw [ite_eq_right big] at eq
    by_cases empty : key = []
    · rw [ite_eq_left empty] at eq
      cases eq
      refine ⟨.pubkeyType, ?_, rfl⟩
      subst empty
      by_cases none : sig = []
      · subst none
        rfl
      · have : sig.isEmpty = false := by simpa using none
        have keep : ¬s.validationWeight - 50 < 0 := fun lt => big ⟨none, by omega⟩
        simp only [this, Bool.not_false, ite_true, Bool.true_and, decide_eq_true_eq, keep,
          ite_false]
        rfl
    · rw [ite_eq_right empty] at eq
      cases eq

/-- A Boolean answer of the helper is the answer of the reference. -/
theorem answer_ok {bit : Bool} (tap : c.sigVersion = .tapscript)
    (no : ¬Tails sig key s.validationWeight) (eq : answer sig key s.validationWeight = .ok bit) :
    checkSignature c s sig key =
      .ok (bit, { s with validationWeight := budgetAfter sig s.validationWeight }) := by
  unfold answer at eq
  unfold checkSignature
  rw [tap]
  by_cases big : sig ≠ [] ∧ s.validationWeight < 50
  · rw [ite_eq_left big] at eq
    cases eq
  · rw [ite_eq_right big] at eq
    by_cases empty : key = []
    · rw [ite_eq_left empty] at eq
      cases eq
    · rw [ite_eq_right empty] at eq
      cases eq
      have full : key.isEmpty = false := by simpa using empty
      by_cases none : sig = []
      · subst none
        simp [full, budgetAfter]
      · have this : sig.isEmpty = false := by simpa using none
        have keep : ¬s.validationWeight - 50 < 0 := fun lt => big ⟨none, by omega⟩
        have other : key.length ≠ 32 := fun is => no ⟨none, by omega, is⟩
        simp [this, keep, full, other, budgetAfter, none]

/-- With the Schnorr check the reference has its verdict. -/
theorem tails_answer (tap : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (yes : Tails sig key s.validationWeight) :
    checkSignature c s sig key =
      match ctx.checkSchnorrSignature annex
          (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s }) sig
          key with
      | .ok _ => .ok (true, { s with validationWeight := s.validationWeight - 50 })
      | .error e => .error (SpendContext.schnorrScriptError e) := by
  obtain ⟨full, big, size⟩ := yes
  unfold checkSignature
  rw [tap, checker]
  have this : sig.isEmpty = false := by simpa using full
  have keep : ¬s.validationWeight - 50 < 0 := by omega
  have filled : key.isEmpty = false := by
    cases key with
    | nil => cases size
    | cons => rfl
  simp only [this, Bool.not_false, ite_true, Bool.true_and, decide_eq_true_eq, keep, ite_false,
    filled, size, decide_true]
  change (do
    let _ ← (ctx.checkSchnorrSignature annex
      (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s }) sig
        key).mapError SpendContext.schnorrScriptError
    Except.ok (true, { s with validationWeight := s.validationWeight - 50 })) = _
  generalize ctx.checkSchnorrSignature annex _ sig key = v
  cases v <;> rfl

/-- The status of a failed Schnorr check. -/
theorem number_status (e : SpendError) :
    Core.SchnorrVerdict.number e =
      word (Spend.statusCode (SpendContext.schnorrScriptError e)).toNat := by
  cases e <;> rfl

end BtcLean.Impl.ISA.X86.TapCheckSig
