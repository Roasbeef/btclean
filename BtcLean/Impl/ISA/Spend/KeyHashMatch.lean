import BtcLean.Impl.ISA.Spend.KeyHashParser
import BtcLean.Impl.ISA.Spend.KeyHashMismatchAgreement

/-!
  # Flagged btcd paths on a selected two-push P2PKH spend

  An unexpected witness selects the public NewEngine error. Otherwise
  both public constructors succeed and the key hash comparison either
  returns an Execute error or leads to the two legacy verifier calls.

  Checked claims:
  * A match reaches both charged CHECKSIG handlers and both linked
    legacy verifier calls with the selected transaction and flag word.
  * The two nested parser calls retain every key and signature byte.
  * At that boundary Script still requires the signature verdict and
    any active DER test. The matching Execute return is outstanding.
  * These three paths cover every selected witness and key hash.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The selected spend reaches both legacy signature and key parsers.
Script still requires the actual signature and any active encoding test. -/
def Matched (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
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
          ∃ p q, ParserReached mr mx flags tx.body i signature key t v p q

/-- A match without an unexpected witness reaches both byte parsers
with the same inputs before either target tests the supplied signature. -/
theorem match_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (combo : flags.witness = true → flags.p2sh = true)
    (allowed : flags.witness = true → tx.inputWitness i = []) :
    Matched flags coins i tx input coin hash signature key := by
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, calls⟩ :=
    sha_of_weight weight member ordered selected spent seq pk size combo allowed
  rw [scriptCheck_keyHash ordered selected spent seq pk size, decide_eq_true same,
    Bool.true_and] at rule
  refine ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, calls, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digests⟩ := calls.digest run seq r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digests, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check⟩ := digests.checkSig run seq size same rl rr xl xr
  obtain ⟨t, v, verifier⟩ := check.invoke run seq size
  exact ⟨rf, xf, check, t, v, verifier, verifier.parse check run seq⟩

/-- Every admissible flag word and selected witness on this P2PKH
template reaches either a checked public rejection agreeing with
Script or both linked byte parser calls with the remaining Script tests. -/
theorem branches_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      Matched flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  split
  · rename_i unexpected
    have early := classify_of_weight weight member ordered selected spent seq pk size combo
    rw [ite_eq_left unexpected] at early
    exact early
  rename_i ordinary
  have empty : flags.witness = true → tx.inputWitness i = [] := by
    intro on
    by_contra ne
    exact ordinary ⟨on, ne⟩
  split
  · rename_i same
    exact match_of_weight weight member ordered selected spent seq pk size same combo empty
  rename_i different
  exact mismatch_of_weight weight member ordered selected spent seq pk size different combo empty

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
