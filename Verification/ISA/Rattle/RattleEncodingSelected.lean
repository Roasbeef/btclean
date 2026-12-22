import RattleEncodingPair

/-!
  # Selecting the x86-64 processor check from a real P2PKH spend

  The original two-push classifier supplies the matched transaction,
  exact linked callers and arbitrary earlier service scratch. Only the
  x86-64 signature encoding method uses Rattle in this statement.

  Checked claims:
  * The existing witness and key-hash rejections remain unchanged.
  * A matching key reaches the paired signature checks and the x86-64
    processor run without assuming a signature verdict.
  * A strict length checkpoint uses the same RV64 and x86-64 inputs.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean (TxBody TxIn Tx Coin)
open BtcLean.Script (Token scriptCheck payToPubKeyHashScript)
open BtcLean.Impl.ISA.Spend (PushSequence keyHashSignature)
open BtcLean.Impl.ISA.Spend.FlaggedConstructors
  (EncodingReached ParserReached VerifierReached Returned LengthReached)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.Spend.FlaggedConstructors
  (Matched MismatchAgreement ShaReached DigestReached CheckReached branches_of_weight)

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : BtcLean.Script.Flags}

/-- For every choice of earlier service scratch, the same selected
input and caller reach the paired encoding witness and its Rattle run. -/
def SelectedEncoding (flags : BtcLean.Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  scriptCheck flags coins i tx =
    (keyHashSignature tx i hash signature.data key.data &&
      (!flags.derSig || BtcLean.Secp256k1.Der.isStrict signature.data.dropLast)) ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Spend.FlaggedConstructors.Observed mr mx flags tx.body i rv x ∧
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
            ∃ method a b, PairedEncoding mr mx flags tx.body i signature key p q method a b

/-- The existing matched path supplies both real parser calls and starts
the processor at precisely the linked x86-64 encoding request. -/
theorem matched_encoding (path : Matched flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash) :
    SelectedEncoding flags coins i tx input coin hash signature key := by
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  refine ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser⟩ := checks rl rr xl xr
  exact ⟨rf, xf, check, t, v, calls, p, q, parser, paired_encoding parser calls run seq⟩

/-- Every selected two-push input follows the established witness and
key-hash branches. The matching branch executes the complete x86-64
encoding decision in Rattle and returns nil or reaches its constructor. -/
theorem btcd_encoding_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      Spend.UnexpectedWitness.Agreement flags coins i tx input coin
    else if BtcLean.Hash160.hash160 key.data = hash then
      SelectedEncoding flags coins i tx input coin hash signature key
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
    exact matched_encoding branches seq pk
  rename_i different
  rw [ite_eq_right different] at branches
  exact branches

#assert_axioms matched_encoding
#assert_axioms btcd_encoding_of_weight

end BtcLean.Impl.ISA.X86.Rattle
