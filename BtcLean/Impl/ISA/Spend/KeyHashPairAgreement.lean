import BtcLean.Impl.ISA.Spend.KeyHashPairReadbacks

/-!
  # Four linked public returns agree on a parsed P2PKH spend

  A weighted block supplies size bounds for the selected transaction.
  The independent checker uses the spent coins in input order. The
  missing-output SINGLE case fixes the legacy digest but leaves the
  signature result to the actual ECDSA test.

  Checked claims:
  * Both btcd and Core, on RV64 and x86-64, return the independent
    verdict for the same input under the stated service contracts.
  * The public error tests and Boolean registers admit reached states
    with that verdict for every input in this family.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- With flags clear and policy off, two complete unlocking pushes,
a matching parsed key, two full-width in-range signature fields and a
missing SINGLE output, all four public verdicts agree with scriptCheck.
Each return has a witness, and the conclusion covers both Boolean values. -/
theorem agree_single_pair_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : keyParses key.data = true) (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 signature.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let result := scriptCheck .none coins i tx
    SinglePairRuns encode sig tx i input coin hash signature key method left right result ∧
      SinglePairReadbacks encode sig tx i input coin hash signature key method
        left right result := by
  have runs := single_pair_four_of_weight rep weight member ordered selected spent seq pk size
    same good last single missing pair first second lo hi
  exact ⟨runs, runs.witness good⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
