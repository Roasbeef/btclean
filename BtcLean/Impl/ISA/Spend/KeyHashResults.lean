import BtcLean.Impl.ISA.Spend.KeyHashPairs
import BtcLean.Impl.ISA.Spend.KeyHashDigest

/-!
  # All four P2PKH callers agree on both hash operands

  We use the same unlocking script, spent output and input
  index throughout. Both btcd machines have pushed the expected
  hash. Both Core machines have it in the remaining program.

  Checked claims:
  * Each linked path produces the specified HASH160 and retains
    the commitment from the selected output.
  * Equality of the actual ranges has the same meaning on all
    four paths, for every allowed choice of scratch memory.

  These are operand readbacks. The instructions for EQUALVERIFY
  and the signature verdict are outside this claim.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer (word)
open Core.SequencePool (reader)
open RV64.EngineWitness (window)

variable {i count : Nat} {sig hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

/-- The two btcd stacks and two Core vectors contain the same
HASH160 of the public key. All four expected operands contain
the same commitment from the script. -/
def HashPairs (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  RV64Pair i count sig hash signature key ∧ X86Pair i count sig hash signature key ∧
    RV64.VerifySplitFixture.KeyHash.HashThrough sig hash signature.data key.data
      (fun _ _ _ _ _ out => Operands out.mem (reader 20) 0x10003 hash key) ∧
    X86.Verify.SequencePool.KeyHash.HashThrough sig hash signature.data key.data
      (fun _ _ _ _ _ out => Operands out.mem (reader 20) 0x10003 hash key)

/-- For an input selected together with its spent coin, the physical
digest and commitment ranges on each path give the same operands. -/
theorem hashPairs_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashPairs i tx.body.inputs.val.length input.scriptSig.code.val hash signature key := by
  have valid : i < tx.body.inputs.val.length := by
    rw [← ordered]
    exact (List.getElem?_eq_some_iff.mp spent).choose
  exact ⟨rvPair size (RV64.EngineWitness.KeyHash.keyHashPushed valid fit seq size),
    xPair size (X86.EngineWitness.KeyHash.keyHashPushed
      (List.getElem?_eq_some_iff.mp selected).choose fit seq size),
    rvCorePair size (RV64.VerifySplitFixture.KeyHash.hashReturned seq pk size),
    xCorePair size (X86.Verify.SequencePool.KeyHash.hashReturned seq pk size)⟩

/-- A block within the weight limit supplies the input bound needed
for the four operand readbacks without any additional size premise. -/
theorem hashPairs_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashPairs i tx.body.inputs.val.length input.scriptSig.code.val hash signature key :=
  hashPairs_four (SequenceFixture.count_of_weight weight member) ordered selected spent seq pk size

end BtcLean.Impl.ISA.Spend.KeyHashFixture
