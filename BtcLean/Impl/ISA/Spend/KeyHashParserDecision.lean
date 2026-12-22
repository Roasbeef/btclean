import BtcLean.Impl.ISA.Spend.KeyHashParserResult

/-!
  # The selected two-push spend through both linked byte-parser returns

  A witness error or key mismatch still reaches a public rejection.
  With a matching commitment, DERSIG selects the length comparisons.
  Otherwise the two empty encoding errors lead to the key test and
  the optional signature test. Both parser returns are checked.

  Checked claims:
  * All earlier and later service scratch choices remain independent.
  * Failed parsing implies rejection by the original Script spend rule.
  * Both linked byte parsers return the computed method and interface.

  A successful parse alone does not establish signature validity.
  The enclosing verifier and the matching Execute return remain open.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- For the selected matching spend with DERSIG off, the two linked
byte parsers return to their verifiers for every service response. -/
def ParserDecision (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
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
                ResultsReached mr mx flags tx.body i signature key method p q c d

/-- The two nil encoding checks lead to computed key and signature
answers and to the measured returns back into parseBaseSigVerifier. -/
theorem EncodingDecision.returns
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (off : flags.derSig = false) :
    ParserDecision flags coins i tx input coin hash signature key := by
  have reject := path.failedParse
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  simp only [off, Bool.not_false, Bool.true_or, Bool.and_true] at rule
  refine ⟨off, rule, reject, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, branch⟩ :=
    checks rl rr xl xr
  rw [ite_eq_right (by simp [off])] at branch
  obtain ⟨c, d, requests⟩ := branch
  have answers := requests.answers enc parser calls run seq
  exact ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc,
    c, d, requests, answers.returns parser run⟩

/-- Every admitted selected spend reaches either an early public
rejection or the encoding path selected by the original DERSIG flag.
When DERSIG is off, both linked byte parsers return to their callers. -/
theorem parser_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      if flags.derSig then EncodingDecision flags coins i tx input coin hash signature key
      else ParserDecision flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  have branches := encoding_of_weight weight member ordered selected spent seq pk size combo
  split
  · rename_i unexpected
    rw [ite_eq_left unexpected] at branches
    exact branches
  rename_i ordinary
  rw [ite_eq_right ordinary] at branches
  split
  · rename_i same
    rw [ite_eq_left same] at branches
    split
    · exact branches
    exact branches.returns seq pk (by simpa using ‹¬ flags.derSig = true›)
  rename_i different
  rw [ite_eq_right different] at branches
  exact branches

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
