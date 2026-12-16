import BtcLean.Impl.ISA.Spend.KeyHashAllFour

/-!
  # Four linked binaries agree on the ordinary signed input

  The selected input and the measured signature and key determine
  the signing message. All four paths include its serialization and
  hashing before the final signature check.

  Checked claims:
  * Both Go error tests and both Core return values agree with scriptCheck.
  * All four have concrete witnesses under the measured service contracts.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Given two complete pushes, a matching parsed key, two full-width
in-range fields with nonzero initial bytes and SIGHASH_ALL, all four
public paths return the clear-flags Script verdict for this input. -/
theorem agree_all_pair_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : keyParses key.data = true)
    (last : signature.data.getLast? = some 1)
    (pair : Pair32 signature.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let ok := scriptCheck .none coins i tx
    AllPairRuns encode sig tx i input coin hash signature key left right ok ∧
      AllPairReadbacks encode sig tx i input coin hash signature key left right ok := by
  have passed := And.intro good (parsedFields pair first second lo hi)
  have regular : ¬(Sighash.isSingle (1 : UInt8).toUInt32 ∧ tx.body.outputs.val.length ≤ i) :=
    fun h => (by decide : ¬Sighash.isSingle (1 : UInt8).toUInt32) h.1
  have core := agree_all_pair_core_of_weight rep weight member ordered selected spent seq pk
    size same good last pair first second lo hi
  have runs : AllPairRuns encode sig tx i input coin hash signature key left right
      (scriptCheck .none coins i tx) :=
    ⟨rvOrdinaryExecute_of_weight weight member ordered selected spent seq pk size same
        passed last regular,
      xOrdinaryExecute_of_weight weight member ordered selected spent seq pk size same
        passed last regular, core.1⟩
  exact ⟨runs, runs.witness good⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
