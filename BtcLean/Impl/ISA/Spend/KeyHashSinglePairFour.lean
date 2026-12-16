import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubOutcome
import BtcLean.Impl.ISA.X86.VerifyUnlockPairWitness
import BtcLean.Impl.ISA.Spend.KeyHashLegacyExecuteRV64
import BtcLean.Impl.ISA.Spend.KeyHashLegacyExecuteX86
import BtcLean.Impl.ISA.Spend.KeyHashParsedPair

/-!
  # One parsed P2PKH input at four public returns

  All four binaries use the same selected input, spent coin and two
  unlocking pushes. SINGLE has no output at that index. Both fields
  have the full width handled by the linked Core parser. Neither
  acceptance nor rejection is a premise.

  Checked claims:
  * The two btcd Execute calls and two Core VerifyScript calls reach
    the independent Script verdict on every admitted service path.
  * The common inputs imply the parser conditions of both clients.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both client pairs reach their public return paths for this verdict
on exactly the same selected input, signature and key. -/
def SinglePairRuns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) : Prop :=
  RVLegacyExecute tx i input hash signature key method verdict ∧
  XLegacyExecute tx i input hash signature key method verdict ∧
  RV64.VerifySplitFixture.KeyHash.PublicSingle encode sig tx i input coin hash signature key
    method left right verdict ∧
  X86.Verify.SequencePool.KeyHash.PublicSingle encode sig tx i input coin hash signature key
    method left right verdict

/-- On a matching parsed P2PKH input with no corresponding SINGLE
output and clear flags, all four linked paths compute the independent
Script verdict for each permitted choice of service replies. -/
theorem single_pair_four_of_weight (rep : Faithful encode sig)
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
    SinglePairRuns encode sig tx i input coin hash signature key method left right
      (scriptCheck .none coins i tx) := by
  have shape := parsedShape good
  have passed := And.intro good (parsedFields pair first second lo hi)
  exact ⟨rvLegacyExecute_of_weight weight member ordered selected spent seq pk size same
      passed last single missing,
    xLegacyExecute_of_weight weight member ordered selected spent seq pk size same
      passed last single missing,
    RV64.VerifySplitFixture.KeyHash.reachPublicPair_of_weight rep weight member ordered
      selected spent seq pk size same shape good last single missing pair first second lo hi,
    X86.Verify.SequencePool.KeyHash.reachPublicPair_of_weight rep weight member ordered
      selected spent seq pk size same shape good last single missing pair first second lo hi⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
