import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Chainstate.Unspendable
/-!
  # Spending an unspendable output fails

  Core keeps outputs whose scriptPubKey `IsUnspendable()` out of its coin
  set (`Chainstate/Unspendable.lean`), on the ground that they can never be
  spent. This module proves that ground for the Lean script judgment: a
  spend of a coin whose scriptPubKey is unspendable fails `scriptCheck`
  under every flag set.

  Both cases fail while evaluating the scriptPubKey, which `verifyScript`
  does in its first step (`verifyLegacyStacks`), before the P2SH and
  witness-program dispatch reads the scriptPubKey's template. So no
  hypothesis about those templates is needed: whatever the flags, an error
  in the scriptPubKey's evaluation is the spend's verdict.

  * A scriptPubKey longer than 10,000 bytes fails the size check of
    `EvalScript` before anything runs (`interpreter.cpp:427-429`), in the
    base signature version `verifyLegacyStacks` uses.
  * A scriptPubKey whose first byte is `OP_RETURN` reads that opcode as its
    first token; the token pushes nothing, counts as the first opcode, is
    not disabled, and runs with no conditional open, so it fails with
    `SCRIPT_ERR_OP_RETURN`.

  Checked claims:

  * `Token.read_opReturn`: the first token of `0x6a :: tail` is the
    `OP_RETURN` opcode with no payload, leaving `tail`.
  * `eval_of_length_gt`: evaluating a script longer than 10,000 bytes in a
    pre-tapscript signature version fails.
  * `eval_opReturn`: evaluating a script whose first byte is `0x6a` fails
    in every signature version.
  * `eval_of_isUnspendable`: evaluating an unspendable script in the base
    signature version fails.
  * `verifyScript_of_isUnspendable`: `verifyScript` fails for every flag
    set, scriptSig and witness when the scriptPubKey is unspendable.
  * `scriptCheck_of_isUnspendable`: `scriptCheck` rejects an input whose
    coin's scriptPubKey is unspendable, under every flag set.
-/

namespace BtcLean.Script

/-- The first token of a script beginning with `0x6a` is the `OP_RETURN`
opcode with no payload, and the rest of the script is left unread. -/
theorem Token.read_opReturn (tail : List UInt8) :
    Token.read 0x6a tail = some (⟨0x6a, []⟩, tail) := by
  simp [Token.read, Token.lengthFieldSize, Token.directPushLength, Serialize.decodeBitVecLE]

/-- Evaluating a script longer than 10,000 bytes in a pre-tapscript
signature version fails, whatever the stack. -/
theorem eval_of_length_gt (flags : Flags) {sigVersion : SigVersion}
    (hpre : sigVersion.isPreTapscript = true) (checker : SignatureChecker)
    (validationWeight : Int) {script : List UInt8} (hlen : 10000 < script.length)
    (stack : List (List UInt8)) :
    eval flags sigVersion checker validationWeight script stack = .error .scriptSize := by
  simp [eval, evalState, hpre, hlen]
  rfl

/-- Evaluating a script whose first byte is `0x6a` fails, in every signature
version and whatever the stack. -/
theorem eval_opReturn (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (tail : List UInt8) (stack : List (List UInt8)) :
    ∃ e, eval flags sigVersion checker validationWeight (0x6a :: tail) stack = .error e := by
  unfold eval evalState
  split_ifs
  · exact ⟨_, rfl⟩
  · have hop : Opcode.ofByte 0x6a = .opReturn := by decide
    have hstep : ∀ ctx n, ∃ e, Interpreter.step ctx ⟨0x6a, []⟩ n
        (ExecState.initial stack validationWeight) = .error e := by
      intro ctx n
      simp only [Interpreter.step, Interpreter.dispatch, Interpreter.countOpcode, hop]
      split_ifs <;> exact ⟨_, rfl⟩
    rw [Interpreter.run]
    split
    · next hread => rw [Token.read_opReturn] at hread; cases hread
    · next token after hread =>
      rw [Token.read_opReturn] at hread
      cases hread
      obtain ⟨e, he⟩ := hstep ⟨flags, sigVersion, checker, 0x6a :: tail⟩
        ((0x6a :: tail).length - tail.length)
      rw [he]
      exact ⟨e, rfl⟩

/-- Evaluating an unspendable script in the base signature version fails,
whatever the stack. -/
theorem eval_of_isUnspendable (flags : Flags) (checker : SignatureChecker)
    (validationWeight : Int) {script : Script} (h : script.isUnspendable = true)
    (stack : List (List UInt8)) :
    ∃ e, eval flags .base checker validationWeight script.code.val stack = .error e := by
  rcases (Script.isUnspendable_iff script).mp h with hhead | hlen
  · cases hcode : script.code.val with
    | nil => simp [hcode] at hhead
    | cons first tail =>
      rw [hcode] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact eval_opReturn flags .base checker validationWeight tail stack
  · exact ⟨_, eval_of_length_gt flags rfl checker validationWeight hlen stack⟩

/-- `verifyScript` fails for every flag set, scriptSig and witness when the
scriptPubKey is unspendable: its first step evaluates the scriptPubKey,
which fails. -/
theorem verifyScript_of_isUnspendable (flags : Flags) (ctx : SpendContext)
    (scriptSig : List UInt8) {scriptPubKey : Script} (h : scriptPubKey.isUnspendable = true)
    (witness : List (List UInt8)) :
    ∃ e, verifyScript flags ctx scriptSig scriptPubKey.code.val witness = .error e := by
  have hlegacy : ∃ e, verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig
      scriptPubKey.code.val = .error e := by
    unfold verifyLegacyStacks
    split
    · exact ⟨_, rfl⟩
    · next stack _ =>
      obtain ⟨e, he⟩ := eval_of_isUnspendable flags (ctx.signatureChecker none none) 0 h stack
      rw [he]
      exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hlegacy
  refine ⟨e, ?_⟩
  unfold verifyScript
  rw [he]
  rfl

/-- `scriptCheck` rejects input `i` of a transaction when coin `i` of the
list has an unspendable scriptPubKey, under every flag set. -/
theorem scriptCheck_of_isUnspendable (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {coin : Coin} (hcoin : coins[i]? = some coin)
    (h : coin.output.scriptPubKey.isUnspendable = true) :
    scriptCheck flags coins i tx = false := by
  unfold scriptCheck
  split_ifs
  · rfl
  · split
    · next input c hinput hc =>
      rw [hcoin] at hc
      cases hc
      obtain ⟨e, he⟩ := verifyScript_of_isUnspendable flags ⟨coins.map Coin.output, i, tx⟩
        input.scriptSig.code.val h (tx.inputWitness i)
      rw [he]
      rfl
    · rfl

end BtcLean.Script
