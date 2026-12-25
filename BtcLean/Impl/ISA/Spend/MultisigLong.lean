import BtcLean.Impl.ISA.Spend.MultisigCounts
import BtcLean.Impl.ISA.Spend.NumberCases

/-!
  # A count of OP_CHECKMULTISIG that is too long

  Checked claims:
  * `checkMultiSig_long`: the reference reports a bad number only for the
    number of keys, or for the number of signatures after the number of keys
    passed its checks.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {verify : Bool} {s : ExecState}

/-- The comparison of signatures and keys never reports a number. -/
private theorem matchSignatures_ne {code : List UInt8} (sigs keys : List (List UInt8)) :
    matchSignatures c code sigs keys ≠ .error .invalidNumber := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> simp [matchSignatures]
  | cons key keys ih =>
    cases sigs with
    | nil => simp [matchSignatures]
    | cons sig sigs =>
      unfold matchSignatures checkSignatureEncoding
      have one := ih sigs
      have two := ih (sig :: sigs)
      aesop (add norm simp [bind, Except.bind])

/-- After both counts no number is read. -/
private theorem afterSigs_ne {keys sigs : Nat} :
    afterSigs c verify s keys sigs ≠ .error .invalidNumber := by
  unfold afterSigs
  split
  · simp
  · dsimp only
    generalize ran : matchSignatures c _ _ _ = answer
    rcases answer with e | ok
    · intro bad
      cases bad
      exact matchSignatures_ne _ _ ran
    · simp only [Except.bind]
      aesop

/-- The two places of a bad number. -/
theorem checkMultiSig_long (bad : checkMultiSig c verify s = .error .invalidNumber) :
    c.sigVersion ≠ .tapscript ∧ ∃ item rest, s.stack = item :: rest ∧
      (ScriptNum.read false 4 item = none ∨ ∃ keys : Nat, ∃ count,
        ScriptNum.read false 4 item = some (keys : Int) ∧ keys ≤ 20 ∧ s.opCount + keys ≤ 201 ∧
        s.stack[keys + 1]? = some count ∧ ScriptNum.read false 4 count = none) := by
  have old : c.sigVersion ≠ .tapscript := by
    intro tap
    rw [checkMultiSig, ite_eq_left tap] at bad
    cases bad
  refine ⟨old, ?_⟩
  cases split : s.stack with
  | nil =>
    rw [checkMultiSig_empty old split] at bad
    cases bad
  | cons item rest =>
    refine ⟨item, rest, rfl, ?_⟩
    rw [checkMultiSig_keys old split] at bad
    rcases readNumber_cases item with ⟨none, -⟩ | ⟨v, some, ok⟩
    · exact .inl none
    rw [ok] at bad
    simp only [Except.bind] at bad
    split at bad
    · cases bad
    rename_i range
    obtain ⟨keys, rfl⟩ : ∃ keys : Nat, v = keys := ⟨v.toNat, by omega⟩
    rw [Int.toNat_natCast] at bad
    unfold afterKeys at bad
    split at bad
    · cases bad
    rename_i few
    split at bad
    · cases bad
    rename_i count at_
    refine .inr ⟨keys, count, some, by omega, by omega, split ▸ at_, ?_⟩
    rcases readNumber_cases count with ⟨none, -⟩ | ⟨v, -, ok⟩
    · exact none
    rw [ok] at bad
    simp only [Except.bind] at bad
    split at bad
    · cases bad
    · exact absurd bad afterSigs_ne

end BtcLean.Impl.ISA.Spend
