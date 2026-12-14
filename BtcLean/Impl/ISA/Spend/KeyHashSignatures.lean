import BtcLean.Impl.ISA.Spend.KeyHashVerdict
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParser
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierParser
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignature
import BtcLean.Impl.ISA.X86.VerifyUnlockSignature

/-!
  # The four signature paths for a matching P2PKH key

  The two btcd executions reach parseBaseSigAndPubkey with the selected
  transaction. The two Core executions reach EvalChecksig with the same
  signature and key. The latter calls still observe the checker argument
  from their frames. No signature return is assumed.

  Checked claims:
  * Each selected matching input reaches the four linked call sites.
  * The independent verdict is the legacy ECDSA check for that input.
  * Signed and malformed cases reach the same sites under opposite verdicts.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (DisjointRead)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

open RV64.EngineWitness.KeyHash in
/-- The RV64 btcd parser receives both unlocking slices and the
selected transaction at the legacy verifier receiver. -/
def RVParser (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  CheckSigThroughIn m i sig hash signature key fun a =>
    ∃ s out, ParserEntry m tx.body i sig hash signature key a s out

open X86.EngineWitness.KeyHash in
/-- The x86-64 btcd parser receives the same arguments through its
own checked ABI and transaction layout. -/
def XParser (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  CheckSigThroughIn m i sig hash signature key fun s =>
    ∃ v out, ParserEntry m tx.body i sig hash signature key s v out

open RV64.VerifySplitFixture.KeyHash in
/-- The RV64 Core helper receives two readable original vectors. -/
def RVSignatureCall (sig hash signature key : List UInt8) : Prop :=
  CheckSigThrough sig hash signature key fun ptr address array s =>
    ∃ t, AtSigCall hash signature key ptr address array s t ∧
      SigOperands signature key ptr address t

open X86.Verify.SequencePool.KeyHash in
/-- The x86-64 Core helper receives the two original vectors in
disjoint allocations after the matching comparison. -/
def XSignatureCall (sig hash signature key : List UInt8) : Prop :=
  ComparedThrough sig hash signature key fun array ptr address _ target u =>
    ∃ entry t, AtSigCall hash signature key array ptr address target u entry t ∧
      Core.Output.Holds t.mem (t.regs 7) ptr (ptr + word signature.length) signature ∧
      Core.Output.Holds t.mem (t.regs 6) address (address + word key.length) key ∧
      DisjointRead ptr signature.length address key.length

/-- The same selected signature and key reach both btcd parser
entries and both Core signature calls. -/
def SignatureSites (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) : Prop :=
  RVParser tx i input hash signature key ∧ XParser tx i input hash signature key ∧
  RVSignatureCall input.scriptSig.code.val hash signature.data key.data ∧
  XSignatureCall input.scriptSig.code.val hash signature.data key.data

/-- The matched input reaches all four sites and its independent
Script verdict reduces to the one required legacy signature check. -/
theorem signatures_four (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    scriptCheck .none coins i tx = keyHashSignature tx i hash signature.data key.data ∧
      SignatureSites tx i input hash signature key := by
  refine ⟨?_, RV64.EngineWitness.KeyHash.verifierParser bounds selected rfl seq size matchKey,
    X86.EngineWitness.KeyHash.verifierParser bounds selected rfl seq size matchKey,
    RV64.VerifySplitFixture.KeyHash.reachSigCall seq pk size matchKey, ?_⟩
  · rw [scriptCheck_keyHash ordered selected spent seq pk size, decide_eq_true matchKey,
      Bool.true_and]
  apply (X86.Verify.SequencePool.KeyHash.reachSigCall seq pk size matchKey).extend
  rintro array ptr address fresh call result target invoked out u _ _ ⟨entry, t, reached⟩
  obtain ⟨_, _, a, b, _, _, gap⟩ := reached.operands
  exact ⟨entry, t, reached, a, b, gap⟩

/-- Block weight suffices for the four signature entries and the
selected legacy check when the unlocking key matches the commitment. -/
theorem signatures_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    scriptCheck .none coins i tx = keyHashSignature tx i hash signature.data key.data ∧
      SignatureSites tx i input hash signature key :=
  signatures_four (TxLimits.of_weight weight member) ordered selected spent seq pk size matchKey

open BtcLean.Secp256k1 BtcLean.Script.Interpreter

/-- A matching key that fails SEC1 parsing or an unparsable DER body
still reaches all four sites. The independent verdict is false. -/
theorem signatures_four_invalid (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (invalid : parseSec1 key.data = none ∨ Der.parseLax signature.data.dropLast = none) :
    scriptCheck .none coins i tx = false ∧ SignatureSites tx i input hash signature key := by
  obtain ⟨check, reached⟩ := signatures_four bounds ordered selected spent seq pk size matchKey
  exact ⟨check.trans (keyHashSignature_invalid invalid), reached⟩

/-- A key and signature for the legacy digest after FindAndDelete
reach all four sites. The independent verdict is true. -/
theorem signatures_four_signed {d k r s : Nat} {hashType : UInt8} (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (encoded : signature.data = Der.encode r s ++ [hashType])
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (pub : parseSec1 key.data = some (Point.smul d Point.generator))
    (signed : Ecdsa.sign d k (natOfBytes (Sighash.legacy
      (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature.data))
      tx i hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck .none coins i tx = true ∧ SignatureSites tx i input hash signature key := by
  obtain ⟨check, reached⟩ := signatures_four bounds ordered selected spent seq pk size matchKey
  rw [encoded] at check signed
  exact ⟨check.trans (keyHashSignature_signed hk0 hkn pub signed), reached⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
