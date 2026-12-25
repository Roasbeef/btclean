import BtcLean.Script.Interpreter.Step

/-!
  # The rules of OP_CHECKSIGVERIFY and OP_CHECKMULTISIGVERIFY in two steps

  btcd runs the VERIFY form of a signature check as the check followed by
  OP_VERIFY with an error code of its own. The Script rule tests the answer
  directly and pushes nothing.

  Checked claims:
  * The rule of each VERIFY form is the rule of the check followed by the rule
    of OP_VERIFY.
  * Neither check makes the main stack longer.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter

variable {ctx : Context} {st mid : ExecState}

/-- The value that a check pushes. -/
theorem castToBool_encodeBool (b : Bool) : castToBool (encodeBool b) = b := by
  cases b <;> decide

/-- The answer of a check on top of the stack, and OP_VERIFY. -/
private theorem verify_answer (b : Bool) (e : ScriptError) (rest : List (List UInt8)) :
    verifyTop e { st with stack := encodeBool b :: rest } =
      if b then .ok { st with stack := rest } else .error e := by
  simp only [verifyTop, castToBool_encodeBool]

/-- OP_CHECKSIGVERIFY is OP_CHECKSIG and then OP_VERIFY. -/
theorem checkSig_verify (ctx : Context) (st : ExecState) :
    checkSig ctx true st = (checkSig ctx false st).bind (verifyTop .checkSigVerify) := by
  unfold checkSig
  split
  · rename_i key sig rest _
    cases checkSignature ctx st sig key with
    | error e => rfl
    | ok out => exact (verify_answer out.1 _ rest).symm
  · rfl

/-- OP_CHECKMULTISIGVERIFY is OP_CHECKMULTISIG and then OP_VERIFY. -/
theorem checkMultiSig_verify (ctx : Context) (st : ExecState) :
    checkMultiSig ctx true st =
      (checkMultiSig ctx false st).bind (verifyTop .checkMultiSigVerify) := by
  unfold checkMultiSig
  split
  · rfl
  split
  · rfl
  rename_i total _ _
  cases readNumber total with
  | error e => rfl
  | ok n =>
    simp only [bind, Except.bind]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rename_i required _
    cases readNumber required with
    | error e => rfl
    | ok k =>
      simp only
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rfl
      simp only [Bool.false_eq_true, ↓reduceIte, verifyTop, castToBool_encodeBool]

/-- OP_CHECKSIG replaces two items by one. -/
theorem checkSig_shorter (h : checkSig ctx false st = .ok mid) :
    mid.stack.length ≤ st.stack.length := by
  unfold checkSig at h
  split at h
  · rename_i key sig rest eq
    cases one : checkSignature ctx st sig key with
    | error e => rw [one] at h; cases h
    | ok out =>
      rw [one] at h
      cases h
      rw [eq]
      simp
  · cases h

/-- OP_CHECKMULTISIG removes at least one item and pushes one. -/
theorem checkMultiSig_shorter (h : checkMultiSig ctx false st = .ok mid) :
    mid.stack.length ≤ st.stack.length := by
  unfold checkMultiSig at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i total tail eq
  cases one : readNumber total with
  | error e => rw [one] at h; cases h
  | ok n =>
    rw [one] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i required _
    cases two : readNumber required with
    | error e => rw [two] at h; cases h
    | ok k =>
      rw [two] at h
      simp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      simp [eq]

end BtcLean.Impl.ISA.Loop
