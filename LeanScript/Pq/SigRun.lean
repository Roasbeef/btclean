import LeanScript.Pq.Run
import LeanScript.Env

/-!
  # Running a signature check in a base-layer leaf

  The run of `<key> OP_CHECKSIG` and `<key> OP_CHECKSIGVERIFY` under the
  base-layer interpreter, for a non-empty key of at most 75 bytes, from a
  ready state. `sig_run_eq_ok_iff` characterizes every successful run: the
  stack had a signature item on top and room for the key; then either the
  item was empty and `OP_CHECKSIG` left an empty element, or the item was
  not empty, 50 units of validation weight were available and were spent,
  the checker accepted the item under the key, and the opcode left `[1]`
  (`OP_CHECKSIG`) or nothing (`OP_CHECKSIGVERIFY`).

  The key's length is not otherwise constrained here: which lengths are
  key types is the checker's decision (`Script.Pq.verifySignature`).
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- The signature opcode token: `OP_CHECKSIGVERIFY` or `OP_CHECKSIG`. -/
def sigToken (verify : Bool) : Token := opToken (if verify then 0xad else 0xac)

/-- A base-layer signature opcode on `key :: sig :: rest` with a non-empty
key and no executed `OP_CODESEPARATOR`. -/
theorem checkSigOp_ready {ctx : Context} {s : ExecState} {key sig : List UInt8}
    {rest : List (List UInt8)} (verify : Bool) (hsep : s.codeSeparator = none) (hne : key ≠ [])
    (hst : s.stack = key :: sig :: rest) :
    checkSigOp ctx verify s =
      if sig = [] then
        if verify then .error .checkSigVerify else .ok { s with stack := [] :: rest }
      else if s.validationWeight - 50 < 0 then .error .tapscriptValidationWeight
      else
        match ctx.checker.checkSchnorr sig key 0xFFFFFFFF with
        | .ok () =>
          .ok { s with stack := if verify then rest else [1] :: rest,
                       validationWeight := s.validationWeight - 50 }
        | .error e => .error e := by
  have hpos : ∀ w : Int, codeSeparatorPosition { s with validationWeight := w } = 0xFFFFFFFF := by
    intro w
    simp [codeSeparatorPosition, hsep]
  unfold checkSigOp
  rw [hst]
  simp only [checkKeyedSignature, List.isEmpty_iff, hne, ite_false, hpos]
  by_cases hsig : sig = []
  · subst hsig
    cases verify <;> simp [encodeBool]
  · by_cases hw : s.validationWeight - 50 < 0
    · simp [hsig, hw]
    · rcases hok : ctx.checker.checkSchnorr sig key 0xFFFFFFFF with e | ⟨⟩
      · simp [hsig, hw]
      · cases verify <;> simp [hsig, hw, encodeBool]

/-- Every successful run of `<key> OP_CHECKSIG` or `<key> OP_CHECKSIGVERIFY`
from a ready state, and nothing else: an empty item under `OP_CHECKSIG`, or
a non-empty item the checker accepts, paid for with 50 units of weight. -/
theorem sig_run_eq_ok_iff {ctx : Context} (hctx : TapContext ctx) {key : List UInt8}
    (hkey : key.length ≤ 75) (hne : key ≠ []) (verify : Bool) {s s' : ExecState} (hs : Ready s) :
    leafRunTokens ctx [pushToken key, sigToken verify] s = .ok s' ↔
      ∃ sig rest, s.stack = sig :: rest ∧ s.stack.length + s.altStack.length + 1 ≤ 1000 ∧
        ((sig = [] ∧ verify = false ∧
            s' = { s with stack := [] :: rest, opcodePosition := s.opcodePosition + 2 }) ∨
          (sig ≠ [] ∧ 50 ≤ s.validationWeight ∧
            ctx.checker.checkSchnorr sig key 0xFFFFFFFF = .ok () ∧
            s' = { s with stack := if verify then rest else [1] :: rest,
                          validationWeight := s.validationWeight - 50,
                          opcodePosition := s.opcodePosition + 2 })) := by
  have hv := hctx.1
  have h₁ : leafStep ctx (pushToken key) 0 s = checkStackSize (push key s) :=
    leafStep_of_execute hv hs.1 (by simp [pushToken]; omega) (pushToken_notDisabled hkey)
      (pushToken_sigFree hkey) (execute_pushToken ctx 0 hkey s)
  have h₂ : ∀ s₁ : ExecState, s₁.conditions.all id = true →
      leafStep ctx (sigToken verify) 0 s₁ = checkSigOp ctx verify s₁ >>= checkStackSize :=
    fun s₁ hexec => leafStep_checkSig verify hexec
  rw [leafRunTokens_cons, h₁, bind_eq_ok]
  constructor
  · rintro ⟨s₁, hs₁, hrun⟩
    obtain ⟨rfl, hroom⟩ := checkStackSize_eq_ok hs₁
    simp only [push, List.length_cons] at hroom
    rw [leafRunTokens_singleton, h₂ _ (by exact hs.1), bind_eq_ok] at hrun
    obtain ⟨s₂, hop, hcheck⟩ := hrun
    obtain ⟨rfl, -⟩ := checkStackSize_eq_ok hcheck
    cases hstack : s.stack with
    | nil =>
      simp [checkSigOp, push, hstack] at hop
    | cons sig rest =>
      rw [checkSigOp_ready
        (s := { push key s with opcodePosition := (push key s).opcodePosition + 1 })
        (sig := sig) (rest := rest) verify hs.2 hne (by simp [push, hstack])] at hop
      refine ⟨sig, rest, rfl, by simp only [hstack, List.length_cons] at hroom ⊢; omega, ?_⟩
      by_cases hsig : sig = []
      · subst hsig
        cases verify
        · simp only [Bool.false_eq_true, ite_false, ite_true, Except.ok.injEq] at hop
          subst hop
          exact .inl ⟨rfl, rfl, rfl⟩
        · simp at hop
      · simp only [hsig, ite_false] at hop
        by_cases hw : s.validationWeight - 50 < 0
        · simp [push, hw] at hop
        · simp only [push, hw, ite_false] at hop
          rcases hok : ctx.checker.checkSchnorr sig key 0xFFFFFFFF with e | ⟨⟩
          · simp [hok] at hop
          · simp only [hok, Except.ok.injEq] at hop
            subst hop
            exact .inr ⟨hsig, by omega, rfl, rfl⟩
  · rintro ⟨sig, rest, hstack, hroom, h⟩
    have hlen := congrArg List.length hstack
    simp only [List.length_cons] at hlen
    refine ⟨{ push key s with opcodePosition := (push key s).opcodePosition + 1 },
      checkStackSize_of_le (by simp [push]; omega), ?_⟩
    rw [leafRunTokens_singleton, h₂ _ (by exact hs.1),
      checkSigOp_ready
        (s := { push key s with opcodePosition := (push key s).opcodePosition + 1 })
        (sig := sig) (rest := rest) verify hs.2 hne (by simp [push, hstack])]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hsig, hw, hok, rfl⟩
    · simp only [ite_true, Bool.false_eq_true, ite_false, bind, Except.bind]
      exact checkStackSize_of_le (by simp [push]; omega)
    · simp only [hsig, ite_false, push, show ¬ s.validationWeight - 50 < 0 by omega, hok, bind,
        Except.bind]
      rw [checkStackSize_of_le (by cases verify <;> simp <;> omega)]

end LeanScript.Pq
