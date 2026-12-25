import BtcLean.Impl.ISA.Spend.ParseFailure

/-!
  # A script over the size limit

  The Script rule accepts scripts of up to 10,000 bytes.

  Checked claims:
  * A base script over this limit never succeeds.
  * If the input script or the output script is longer, then the full Script check refuses the
    spend, for all flags and witnesses.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- A base script that succeeds has at most 10,000 bytes. -/
theorem short_of_eval_base {flags : Flags} {checker : SignatureChecker} {bytes : List UInt8}
    {stack final : List (List UInt8)} (ok : eval flags .base checker 0 bytes stack = .ok final) :
    bytes.length ≤ 10000 := by
  unfold eval evalState at ok
  split at ok
  · cases ok
  · next small =>
    simpa [SigVersion.isPreTapscript] using small

/-- If one of both scripts is too long, then the Script rule fails. -/
theorem verifyScript_long (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    {sig pk : List UInt8} (long : 10000 < sig.length ∨ 10000 < pk.length) :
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
      have := short_of_eval_base left
      have := short_of_eval_base right
      omega

/-- The full Script check refuses every spend with a script of more than 10,000 bytes. -/
theorem scriptCheck_long (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
    {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (long : 10000 < input.scriptSig.code.val.length ∨
      10000 < coin.output.scriptPubKey.code.val.length) :
    scriptCheck flags coins i tx = false := by
  obtain ⟨_, failed⟩ := verifyScript_long flags ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i)
    long
  rw [scriptCheck_eq flags ordered selected spent, failed]
  rfl

end BtcLean.Impl.ISA.Spend
