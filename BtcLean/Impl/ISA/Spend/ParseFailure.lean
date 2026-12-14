import BtcLean.Impl.ISA.Spend.Parse
import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Interpreter.Properties

/-!
  # Malformed pushes anywhere in the two base scripts

  The independent interpreter reads each full token before dispatch,
  including tokens inside inactive branches. Earlier failures can change
  which error is reported. They cannot turn a malformed script into a
  successful base execution.

  Checked claims:
  * A successful base evaluation accounts for every script byte.
  * If either the selected input's scriptSig or the spent coin's
    scriptPubKey is malformed, scriptCheck rejects before evaluating
    any redeem script or witness program.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- A successful interpreter run reads all remaining bytes. -/
theorem parses_of_run {bytes : List UInt8} {ctx : Context} {s t : ExecState}
    (ok : run ctx bytes s = .ok t) : Parses bytes := by
  cases bytes with
  | nil => exact parses_nil
  | cons op tail =>
    cases h : Token.read op tail with
    | none =>
      rw [run_cons_of_read_none s h] at ok
      cases ok
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      rw [run_cons_of_read s h] at ok
      cases hs : step ctx token (ctx.script.length - rest.length) s with
      | error e => rw [hs] at ok; cases ok
      | ok next =>
        rw [hs] at ok
        exact (parses_cons op tail).mpr ⟨token, rest, h, parses_of_run ok⟩
termination_by bytes.length
decreasing_by
  subst_vars
  exact Token.read_progress h

/-- A successful base script evaluation consumed every token, for
any signature checker and initial stack. -/
theorem parses_of_eval_base {flags : Flags} {checker : SignatureChecker}
    {bytes : List UInt8} {stack final : List (List UInt8)}
    (ok : eval flags .base checker 0 bytes stack = .ok final) : Parses bytes := by
  unfold eval evalState at ok
  split at ok
  · cases ok
  · cases h : run ⟨flags, .base, checker, bytes⟩ bytes (ExecState.initial stack 0) with
    | error e => rw [h] at ok; cases ok
    | ok t => exact parses_of_run h

/-- If either base script is malformed, the base evaluations fail
before witness or P2SH processing, possibly at an earlier opcode. -/
theorem verifyScript_parseFailure (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) {sig pk : List UInt8}
    (bad : ¬Parses sig ∨ ¬Parses pk) :
    ∃ e, verifyScript flags ctx sig pk witness = .error (.script e) := by
  cases left : eval flags .base (ctx.signatureChecker none none) 0 sig [] with
  | error e =>
    refine ⟨e, ?_⟩
    simp only [verifyScript, verifyLegacyStacks, left]
    rfl
  | ok stack =>
    cases right : eval flags .base (ctx.signatureChecker none none) 0 pk stack with
    | error e =>
      refine ⟨e, ?_⟩
      simp only [verifyScript, verifyLegacyStacks, left, right]
      rfl
    | ok final =>
      exact False.elim ((bad.resolve_left (not_not.mpr (parses_of_eval_base left)))
        (parses_of_eval_base right))

/-- A malformed unlocking or locking script at the selected input
makes scriptCheck reject for all flags and witnesses. -/
theorem scriptCheck_parseFailure (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (bad : ¬Parses input.scriptSig.code.val ∨ ¬Parses coin.output.scriptPubKey.code.val) :
    scriptCheck flags coins i tx = false := by
  obtain ⟨_, failed⟩ := verifyScript_parseFailure flags ⟨coins.map Coin.output, i, tx⟩
    (tx.inputWitness i) bad
  rw [scriptCheck_eq flags ordered selected spent, failed]
  rfl

end BtcLean.Impl.ISA.Spend
