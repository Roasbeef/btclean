import BtcLean.Impl.ISA.Spend.KeyHashVerifierTerminal

/-!
  # The selected flagged spend through the btcd parse-error return

  Witness rejection, hash mismatch and encoding checks use the same
  selected transaction and ordered coins. On the lax encoding path
  an invalid key or signature now reaches both public Execute returns.
  A successful parse reaches the verifier. Its signature decision
  remains separate from the parser result.

  Checked claims:
  * The returned error tables give the independent Script verdict.
  * The six hash, four comparison, parser and classifier scratch
    choices remain independent.
  * Both valid parses reach the measured verifier calls.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- A matched spend without DERSIG takes the original parser and
constructor branches on both targets. For every service response
either the verifier is called or the public caller receives the
same false verdict as the selected Script spend. -/
def VerifierDecision (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  flags.derSig = false ∧
  scriptCheck flags coins i tx = keyHashSignature tx i hash signature.data key.data ∧
  (keyParses key.data = false ∨ signatureParses signature.data.dropLast = false →
    scriptCheck flags coins i tx = false) ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Observed mr mx flags tx.body i rv x ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash signature key rv x r g ∧
    ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
      DigestReached mr mx flags tx.body i sig hash signature key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ∀ rl rr xl xr, ∃ rf xf,
        CheckReached mr mx flags tx.body i sig hash signature key rv x z w rl rr xl xr rf xf ∧
        ∃ t v, VerifierReached mr mx flags tx.body i sig signature key rf xf t v ∧
          ∃ p q, ParserReached mr mx flags tx.body i signature key t v p q ∧
            ∃ method a b, EncodingReached mr mx flags tx.body i signature key p q method a b ∧
              ∃ c d, KeyParserReached mr mx flags tx.body i signature key method p q a b c d ∧
                TerminalsReached mr mx flags tx.body i sig hash signature key method p q c d
                  rf xf (scriptCheck flags coins i tx)

/-- Each reached parser reply resumes its real caller. Every parse
error propagates through the CHECKSIG nil push and the public RET. -/
theorem ParserDecision.terminal
    (path : ParserDecision flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    VerifierDecision flags coins i tx input coin hash signature key := by
  obtain ⟨off, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := id path
  refine ⟨off, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, replies⟩ :=
    checks rl rr xl xr
  have choices := replies.choose parser calls check run seq size
  have records := choices.build parser calls run
  have routes := records.route parser calls check run
  exact ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests,
    routes.terminal path parser calls check run seq size⟩

/-- Every selected two-push spend reaches the branch dictated by
the actual witness, key hash and flags. A failed lax parse reaches
both public Execute returns with the independent Script verdict. -/
theorem verifier_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      if flags.derSig then EncodingDecision flags coins i tx input coin hash signature key
      else VerifierDecision flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  have branches := parser_of_weight weight member ordered selected spent seq pk size combo
  split_ifs at branches ⊢
  · exact branches
  · exact branches
  · exact branches.terminal seq pk size
  exact branches

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
