import BtcLean.Impl.ISA.Spend.KeyHashEncodingLength
import BtcLean.Impl.ISA.Spend.KeyHashKeyParser

/-!
  # The flagged two-push btcd classifier through the encoding decisions

  The two early rejections are public returns. A matching key takes
  the selected transaction and signature to the same next check on
  both architectures. No signature validity premise is required.

  Checked claims:
  * DERSIG reaches the two length comparisons and corresponding branches.
  * Without DERSIG both checks return nil and the original key reaches
    ECDSAPubKeyParses with its call context and access permissions.
  * The public constructor and Execute rejection cases are unchanged.

  These matching paths leave the final signature verdict open.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- A matching spend reaches the encoding decision for every choice of
earlier service scratch. The active DERSIG bit selects the size tests.
The other path reaches the key parser after both nil returns. -/
def EncodingDecision (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  scriptCheck flags coins i tx =
    (keyHashSignature tx i hash signature.data key.data &&
      (!flags.derSig || Der.isStrict signature.data.dropLast)) ∧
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
              if flags.derSig then
                ∃ c d, LengthReached mr mx flags tx.body i signature method p q a b c d
              else
                ∃ c d, KeyParserReached mr mx flags tx.body i signature key method p q a b c d

/-- Both actual signature encoding calls continue from the matching
parser entries to the length branches or the public-key parse request. -/
theorem Matched.encoding (path : Matched flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash) :
    EncodingDecision flags coins i tx input coin hash signature key := by
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  refine ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser⟩ := checks rl rr xl xr
  obtain ⟨method, a, b, enc⟩ := parser.encoding calls run seq
  refine ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, ?_⟩
  split
  · exact enc.length parser calls run seq ‹flags.derSig = true›
  exact enc.parseKey parser calls run seq (by simpa using ‹¬ flags.derSig = true›)

/-- For any selected two-push spend the supplied flags determine the
witness rejection, the key mismatch rejection or the two checked
signature encoding paths on a matching key. -/
theorem encoding_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      EncodingDecision flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  have branches := branches_of_weight weight member ordered selected spent seq pk size combo
  split
  · rename_i unexpected
    rw [ite_eq_left unexpected] at branches
    exact branches
  rename_i ordinary
  rw [ite_eq_right ordinary] at branches
  split
  · rename_i same
    rw [ite_eq_left same] at branches
    exact branches.encoding seq pk
  rename_i different
  rw [ite_eq_right different] at branches
  exact branches

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
