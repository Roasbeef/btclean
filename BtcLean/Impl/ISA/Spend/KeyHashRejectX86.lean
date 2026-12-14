import BtcLean.Impl.ISA.Spend.KeyHashReject
import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.X86.EngineWitnessEqualFinished

/-!
  # x86-64 btcd rejection of a mismatching public key

  The same index and scripts select the independent Script input
  and the concrete constructor. Only the selected transaction fields
  and both scripts are represented. All Go services and primitive
  replies remain those of the checked P2PKH path.

  Checked claims:
  * A mismatch returns error 21 from Execute with the exact message.
  * The observed nil-interface test agrees with scriptCheck under
    zero flags, without assumptions about the signature or checker.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {i count : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {sig hash : List UInt8}

/-- The selected slot supplies the actual scriptSig and the locking
slice comes from the spent coin. The checked rejection exposes the
same final error object and observed Boolean for every scratch choice. -/
def XRejects (i count : Nat) (sig hash : List UInt8) (signature key : Token)
    (verdict : Bool) : Prop :=
  let pk := payToPubKeyHashScript hash
  let m := DigestLayout.memory i count sig pk
  let r := Split.regs i pk
  (∃ e : Entry (X86.UserSpan permissions.readable) m old (r 7) (r 6) i count sig.length,
    e.script = 0xc000 ∧ e.cap = word sig.length ∧
    ∀ j (hj : j < sig.length), m (e.script + word j) = sig[j].toBitVec) ∧
  r 8 = 0 ∧ r 0 = 0x9000 ∧ r 3 = word pk.length ∧ r 1 = word pk.length ∧
  (∀ j (hj : j < pk.length), m (r 0 + word j) = pk[j].toBitVec) ∧
  EqualThrough i count sig hash signature key fun u =>
    ∀ left right : Memory, ∃ y result final,
      VerifiedEqual m sig hash signature key u y left right ∧
      EqualReturns y result ∧ EqualRejected m result final ∧ (final.regs 0 == 0) = verdict

/-- Under the concrete input count bound, both script slices are
read back byte for byte and every reached rejection yields false. -/
theorem xRejects (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20)
    (different : Hash160.hash160 key.data ≠ hash) :
    XRejects i count sig hash signature key false := by
  have small := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  refine ⟨⟨DigestLayout.entry valid fit small short, rfl, rfl, SplitFixture.unlocking ok⟩,
    rfl, rfl, rfl, rfl,
    SplitFixture.locking ok, ?_⟩
  apply EqualThrough.continueWith (equalFinished valid fit seq size)
  intro _ _ _ _ _ _ _ _ responses left right
  obtain ⟨y, result, tested, returns, exit⟩ := responses left right
  rw [EqualEndpoint, ite_eq_right different] at exit
  obtain ⟨final, rejected⟩ := exit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observed, _⟩ := id rejected
  exact ⟨y, result, final, tested, returns, rejected, observed⟩

/-- At the same selected input and spent output, the checked x86-64
Execute return agrees with the independent rejection under zero flags. -/
theorem xReject (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false ∧
      XRejects i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
        (scriptCheck .none coins i tx) := by
  have verdict := scriptCheck_keyHashReject ordered selected spent rfl pk seq size different
  refine ⟨verdict, ?_⟩
  rw [verdict]
  exact xRejects (List.getElem?_eq_some_iff.mp selected).choose fit seq size different

/-- Block weight supplies the transaction input bound for the
same checked rejection and independent verdict. -/
theorem xReject_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false ∧
      XRejects i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
        (scriptCheck .none coins i tx) :=
  xReject (SequenceFixture.count_of_weight weight member) ordered selected spent seq pk size
    different

end BtcLean.Impl.ISA.Spend.KeyHashFixture
