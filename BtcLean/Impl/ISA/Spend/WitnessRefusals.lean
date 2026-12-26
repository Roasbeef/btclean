import BtcLean.Impl.ISA.RedeemPush
import BtcLean.Script.Spend.EcdsaScripts
import BtcLean.Script.Spend.ScriptCheck

/-!
  # The three witness refusals of the Script rule

  An implementation can refuse these spends before it runs a script. The Script rule
  runs the scripts first, but it never accepts them.

  Checked claims: with the witness rule, the Script rule refuses
  * a native witness program with an input script that is not empty;
  * a nested witness program with any other input script than its canonical push;
  * a witness if neither the locking script nor the redeem script is a witness program.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {flags : Flags} {ctx : SpendContext} {sig pk program : List UInt8}
  {witness : List (List UInt8)} {ver : Nat}

/-- If the scripts of a spend run, then the stack before the locking script comes from the
input script. -/
private theorem stack_of {checker : SignatureChecker} {stack : List (List UInt8)}
    (ok : verifyLegacyStacks flags checker sig pk = .ok stack) :
    eval flags .base checker 0 sig [] = .ok stack := by
  unfold verifyLegacyStacks at ok
  split at ok
  · cases ok
  next eq =>
    rw [eq]
    split at ok
    · cases ok
    · cases ok
    · split at ok
      · cases ok
        rfl
      · cases ok

/-- A native witness program needs an empty input script. -/
theorem refuses_malleated (on : flags.witness = true)
    (found : witnessProgram? pk = some (ver, program)) (given : sig ≠ []) :
    spendVerdict (verifyScript flags ctx sig pk witness) = false := by
  unfold verifyScript
  cases verifyLegacyStacks flags (ctx.signatureChecker none none) sig pk <;>
    simp [on, found, given, bind, Except.bind, spendVerdict]

/-- A nested witness program needs its canonical push as the input script. -/
theorem refuses_wrapped (on : flags.witness = true) (active : flags.p2sh = true)
    (lock : isPayToScriptHash pk = true) (plain : witnessProgram? pk = none)
    (short : sig.length ≤ 10000) (push : isPushOnly sig = true)
    (found : witnessProgram? ((Token.readAll sig).getLast?.getD ⟨0, []⟩).data =
      some (ver, program))
    (wrong : ∀ redeem, witnessProgram? redeem = some (ver, program) → sig ≠ pushEncoding redeem) :
    spendVerdict (verifyScript flags ctx sig pk witness) = false := by
  unfold verifyScript
  cases ok : verifyLegacyStacks flags (ctx.signatureChecker none none) sig pk with
  | error => rfl
  | ok stack =>
    simp only [bind, Except.bind, on, plain, active, lock, Bool.and_self, ite_true]
    have no : ∃ e, verifyPayToScriptHash flags ctx sig witness stack = .error e := by
      unfold verifyPayToScriptHash
      rw [push, Bool.not_true, ite_eq_right Bool.false_ne_true]
      cases stack with
      | nil => exact ⟨_, rfl⟩
      | cons redeem rest =>
        have same := (Loop.redeem_program short push (stack_of ok)).trans found
        simp only [on, same, ite_eq_left (wrong redeem same)]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩
    obtain ⟨e, no⟩ := no
    rw [no]
    rfl

/-- A witness needs a witness program. -/
theorem refuses_unexpected (on : flags.witness = true) (plain : witnessProgram? pk = none)
    (short : sig.length ≤ 10000) (given : witness ≠ [])
    (absent : isPayToScriptHash pk = true → isPushOnly sig = true →
      witnessProgram? ((Token.readAll sig).getLast?.getD ⟨0, []⟩).data = none) :
    spendVerdict (verifyScript flags ctx sig pk witness) = false := by
  unfold verifyScript
  cases ok : verifyLegacyStacks flags (ctx.signatureChecker none none) sig pk with
  | error => rfl
  | ok stack =>
    have wit : (!witness.isEmpty) = true := by simpa using given
    simp only [bind, Except.bind, on, plain, Bool.true_and, Bool.false_or, wit, Bool.and_true]
    split
    · next both =>
      obtain ⟨-, lock⟩ := Bool.and_eq_true_iff.mp both
      have no : (∃ e, verifyPayToScriptHash flags ctx sig witness stack = .error e) ∨
          verifyPayToScriptHash flags ctx sig witness stack = .ok false := by
        unfold verifyPayToScriptHash
        cases push : isPushOnly sig with
        | false => exact .inl ⟨_, rfl⟩
        | true =>
          rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
          cases stack with
          | nil => exact .inl ⟨_, rfl⟩
          | cons redeem rest =>
            have same := (Loop.redeem_program short push (stack_of ok)).trans (absent lock push)
            simp only [same]
            split
            · exact .inl ⟨_, rfl⟩
            · exact .inl ⟨_, rfl⟩
            · split
              · exact .inl ⟨_, rfl⟩
              · exact .inr (by cases flags.witness <;> rfl)
      rcases no with ⟨e, no⟩ | no <;> rw [no] <;> rfl
    · rfl

end BtcLean.Impl.ISA.Spend
