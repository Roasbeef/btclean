import BtcLean.Impl.ISA.Spend.KeyHashBool
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCommitment
import BtcLean.Impl.ISA.X86.VerifyUnlockHashComplete
import BtcLean.Impl.ISA.Spend.KeyHashResults

/-!
  # Four checked P2PKH stack results for the selected input

  Both Core interpreters have published the digest and retain
  the commitment in the program. Both btcd interpreters have
  consumed the digest and commitment and pushed the Boolean.

  Checked claims:
  * Both btcd stacks encode the comparison as Script does.
  * Both Core stacks hold the digest under that comparison.
  * All four results use one selected input and spent output.

  These claims stop before the EQUALVERIFY branches and CHECKSIG.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script

variable {i count : Nat} {sig hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

/-- The RV64 handler's third slice reads back as the indicated bytes. -/
def RV64Result (i count : Nat) (sig hash : List UInt8) (signature key : Token)
    (result : List UInt8) : Prop :=
  let m := RV64.EngineWitness.DigestLayout.memory i count sig (payToPubKeyHashScript hash)
  RV64.EngineWitness.KeyHash.EqualThrough i count sig hash signature key fun v =>
    ∃ s out, RV64.EngineWitness.KeyHash.PlacedEqual m sig hash signature key v s out ∧
      comparisonBytes out.mem = result

/-- The x86-64 handler's third slice reads back as the indicated bytes. -/
def X86Result (i count : Nat) (sig hash : List UInt8) (signature key : Token)
    (result : List UInt8) : Prop :=
  let m := X86.EngineWitness.DigestLayout.memory i count sig (payToPubKeyHashScript hash)
  X86.EngineWitness.KeyHash.EqualReady i count sig hash signature key fun _ z =>
    ∃ s t out, X86.EngineWitness.KeyHash.EqualCall m sig hash signature key z s ∧
      X86.EngineWitness.KeyHash.EqualityResult m sig hash signature key s t out ∧
      comparisonBytes out.mem = result

/-- Every reached RV64 comparison leaves the specified encoding. -/
theorem rvResult (placed : RV64.EngineWitness.KeyHash.EqualPlaced i count sig hash signature key) :
    RV64Result i count sig hash signature key
      (Interpreter.encodeBool (decide (Hash160.hash160 key.data = hash))) := by
  apply RV64.EngineWitness.KeyHash.EqualThrough.continueWith placed
  rintro _ _ _ _ _ ⟨s, out, seen⟩
  exact ⟨s, out, seen, rvBool seen⟩

/-- Every reached x86-64 comparison leaves the specified encoding. -/
theorem xResult (placed : X86.EngineWitness.KeyHash.EqualPlaced i count sig hash signature key) :
    X86Result i count sig hash signature key
      (Interpreter.encodeBool (decide (Hash160.hash160 key.data = hash))) := by
  apply X86.EngineWitness.KeyHash.HashThrough.continueWith placed
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, code, s, result, last, call, seen⟩
  exact ⟨origin, t, v, out, z, back, kept, path, ready, items, pushed, trace, again,
    operands, code, s, result, last, call, seen, xBool seen⟩

/-- Both btcd callers publish the same bytes. Each Core interpreter
retains the same public key, computed digest and pending commitment. -/
def HashStacks (i count : Nat) (sig hash : List UInt8) (signature key : Token)
    (result : List UInt8) : Prop :=
  RV64Result i count sig hash signature key result ∧
  X86Result i count sig hash signature key result ∧
  RV64.VerifySplitFixture.KeyHash.AtCommitment sig hash signature.data key.data ∧
  X86.Verify.SequencePool.KeyHash.HashThrough sig hash signature.data key.data
    fun array ptr address fresh call out =>
      ∃ ended, X86.Verify.SequencePool.KeyHash.HashComplete hash signature.data key.data
        ptr address array fresh call out ended

/-- Both btcd comparisons publish Script's Boolean encoding and
both Core stacks contain the same HASH160 for this spend. -/
theorem hashStacks_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashStacks i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
      (Interpreter.encodeBool (decide (Hash160.hash160 key.data = hash))) := by
  have valid : i < tx.body.inputs.val.length := by
    rw [← ordered]
    exact (List.getElem?_eq_some_iff.mp spent).choose
  exact ⟨rvResult (RV64.EngineWitness.KeyHash.equalPlaced valid fit seq size),
    xResult (X86.EngineWitness.KeyHash.equalPlaced
      (List.getElem?_eq_some_iff.mp selected).choose fit seq size),
    RV64.VerifySplitFixture.KeyHash.reachCommitment seq pk size,
    X86.Verify.SequencePool.KeyHash.stackHash seq pk size⟩

/-- A block within the weight limit supplies the input bound needed
for the four stack results without any additional size premise. -/
theorem hashStacks_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashStacks i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
      (Interpreter.encodeBool (decide (Hash160.hash160 key.data = hash))) :=
  hashStacks_four (SequenceFixture.count_of_weight weight member) ordered selected spent seq pk size

end BtcLean.Impl.ISA.Spend.KeyHashFixture
