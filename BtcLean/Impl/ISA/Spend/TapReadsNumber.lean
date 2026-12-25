import BtcLean.Impl.ISA.Spend.NumberCases
import BtcLean.Impl.ISA.Spend.ReadsNumber

/-!
  # The signature opcodes of a tapscript and bad numbers

  Only OP_CHECKSIGADD reads a number. The signature check itself has other
  errors, as long as the Schnorr check of the transaction does not report a
  number.

  Checked claims:
  * `signatureChecker_plain`: the Schnorr check of an input never reports a
    number.
  * `handle_checkSig_ne`: so OP_CHECKSIG and OP_CHECKSIGVERIFY never end with
    the error for a bad number.
  * `checkSigAdd_long`: OP_CHECKSIGADD ends with it only if the middle
    operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- The Schnorr check of this checker never reports a bad number. -/
def PlainChecker (c : SignatureChecker) : Prop :=
  ∀ sig key position, c.checkSchnorr sig key position ≠ .error .invalidNumber

/-- The checker of an input has this property. -/
theorem signatureChecker_plain {ctx : SpendContext} {annex : Option (List UInt8)}
    {leaf : Option Hash256} : PlainChecker (ctx.signatureChecker annex leaf) := by
  intro sig key position
  cases leaf with
  | none => simp [SpendContext.signatureChecker]
  | some leaf =>
    simp only [SpendContext.signatureChecker]
    generalize ctx.checkSchnorrSignature annex _ sig key = result
    cases result with
    | ok _ => simp [Except.mapError]
    | error e => cases e <;> simp [Except.mapError, SpendContext.schnorrScriptError]

variable {c : Context} {s : ExecState} {sig key data : List UInt8} {n : Nat}

/-- One signature check has other errors. -/
theorem checkSignature_ne (plain : PlainChecker c.checker) :
    checkSignature c s sig key ≠ .error .invalidNumber := by
  unfold checkSignature
  cases c.sigVersion
  case tapscript =>
    intro bad
    simp only [bind, Except.bind] at bad
    repeat' split at bad
    all_goals cases bad
    all_goals exact plain _ _ _ (by assumption)
  all_goals
    unfold checkSignatureEncoding
    aesop (add norm simp [bind, Except.bind])

/-- So has OP_CHECKSIG or OP_CHECKSIGVERIFY. -/
theorem checkSig_ne_number {verify : Bool} (plain : PlainChecker c.checker) :
    checkSig c verify s ≠ .error .invalidNumber := by
  intro bad
  unfold checkSig at bad
  split at bad
  · simp only [bind, Except.bind] at bad
    split at bad
    · rename_i failed
      cases bad
      exact checkSignature_ne plain failed
    · repeat' split at bad
      all_goals cases bad
  · cases bad

/-- The same in a branch that may not run. -/
theorem handle_checkSig_ne {op : UInt8} (is : op = 0xac ∨ op = 0xad)
    (plain : PlainChecker c.checker) : handle c op data n s ≠ .error .invalidNumber := by
  unfold handle
  split
  · rcases is with rfl | rfl <;> exact checkSig_ne_number plain
  · rcases is with rfl | rfl <;> exact fun bad => nomatch (show Except.ok s = _ from bad)

/-- OP_CHECKSIGADD reports a bad number only for the middle operand. -/
theorem checkSigAdd_long (plain : PlainChecker c.checker)
    (bad : checkSigAdd c s = .error .invalidNumber) : ∃ key num sig rest,
      s.stack = key :: num :: sig :: rest ∧ ScriptNum.read false 4 num = none := by
  unfold checkSigAdd at bad
  split at bad
  · cases bad
  split at bad
  · rename_i key num sig rest stack
    refine ⟨key, num, sig, rest, stack, ?_⟩
    rcases readNumber_cases num with ⟨read, -⟩ | ⟨v, -, ok⟩
    · exact read
    · simp only [ok, bind, Except.bind] at bad
      split at bad
      · rename_i failed
        cases bad
        exact absurd failed (checkSignature_ne plain)
      · cases bad
  · cases bad

end BtcLean.Impl.ISA.Spend
