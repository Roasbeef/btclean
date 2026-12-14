import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHash
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFixture
import BtcLean.Impl.ISA.X86.EngineWitnessKeyHash
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolKeyHash
import BtcLean.Impl.ISA.Spend.SequenceBound

/-!
  # The same P2PKH input at four linked interpreters

  A pair of data pushes supplies the signature and public key.
  Both btcd engines have executed OP_DUP. The two Core interpreters
  are at its handler entry. Neither byte string needs to be valid
  cryptographic input to reach these points.

  Checked claims:
  * Independent evaluation puts the public key on top and the
    first locking step duplicates it, charging one operation.
  * The four linked prefixes use the same input and spent coin.
  * Block weight suffices for both constructor array bounds.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Independent execution reaches the two stacks represented before
and after OP_DUP, with one charged operation and one consumed byte. -/
theorem stack_after_dup {sig : List UInt8} (seq : PushSequence sig [signature, key])
    (size : hash.length = 20) (checker : SignatureChecker) :
    payToPubKeyHashScript hash = 118 :: 169 :: 20 :: (hash ++ [136, 172]) ∧
      Token.read 118 (169 :: 20 :: (hash ++ [136, 172])) =
        some (⟨118, []⟩, 169 :: 20 :: (hash ++ [136, 172])) ∧
      eval .none .base checker 0 sig [] = .ok [key.data, signature.data] ∧
      Interpreter.step ⟨.none, .base, checker, payToPubKeyHashScript hash⟩ ⟨118, []⟩ 1
        (ExecState.initial [key.data, signature.data] 0) =
        .ok ⟨[key.data, key.data, signature.data], [], [], 1, 1, none, 0⟩ :=
  ⟨keyHashEncoding size, rfl,
    eval_pushSequence .none checker seq (seq.pairLength.trans (by decide)) (by simp), rfl⟩

/-- Both btcd engines have a third slot for the key at the next
Step. Both Core verifiers have the original pair at the leading
handler. Each cursor points to OP_HASH160. -/
def Prefixes (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  RV64.EngineWitness.KeyHash.Run i count sig hash signature key ∧
    X86.EngineWitness.KeyHash.Run i count sig hash signature key ∧
    RV64.VerifySplitFixture.KeyHash.Arrived sig hash signature.data key.data ∧
    X86.Verify.SequencePool.KeyHash.Arrived sig hash signature.data key.data

/-- All four linked callers reach their stated positions for the
same two pushes and the P2PKH output selected by the input. -/
theorem reach_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Prefixes i tx.body.inputs.val.length input.scriptSig.code.val hash signature key :=
  ⟨RV64.EngineWitness.KeyHash.selected ordered selected spent rfl pk seq size fit,
    X86.EngineWitness.KeyHash.selected ordered selected spent rfl pk seq size fit,
    RV64.VerifySplitFixture.KeyHash.reach seq pk size,
    X86.Verify.SequencePool.KeyHash.reach seq pk size⟩

/-- Any transaction in a block within the weight limit supplies
enough room for all four prefixes of the selected P2PKH spend. -/
theorem reach_four_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Prefixes i tx.body.inputs.val.length input.scriptSig.code.val hash signature key :=
  reach_four (SequenceFixture.count_of_weight weight member) ordered selected spent seq pk size

end BtcLean.Impl.ISA.Spend.KeyHashFixture
