import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyAgreement

/-!
  # The selected x86-64 input reaches the hash call

  The transaction is installed before VerifyScript. The same memory
  supplies the checker fields at the hash call. The responder choices
  in the prior hash and comparison calls remain universally quantified.

  Checked claims:
  * Each matching input with two pushes and a key of the required
    shape reaches the hash routine with the legacy transaction intact.
  * For a transaction in a weight-bounded block the functional test
    on the local copies gives the selected clear-flags Script verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
  {sigToken keyToken : Script.Token}

/-- With this caller installed at entry every admitted response sequence
reaches the hash call on the selected transaction and its two copies. -/
theorem reachLegacyHash (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ method t,
        LegacyHashEntry tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachSignatureHash seq pk size same good).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨method, t, route⟩
  exact ⟨method, t, SignatureHashPath.legacy route limits selected size
    (seq.bounds sigToken (by simp)).2⟩

variable {b : BtcLean.Block} {coins : List Coin}

/-- The checker fields and expected local ECDSA test agree with the
selected clear-flags Script input for every admitted prior response. -/
theorem reachLegacyHash_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ method t,
        LegacyHashEntry tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t ∧ signatureTest t = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacyHash (Spend.TxLimits.of_weight weight member) selected seq pk size
    same good).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨method, t, route⟩
  exact ⟨method, t, route, route.agrees weight member orderedCoins selected spent seq pk
    size same good⟩

/-- A concrete route from the two scripts reaches the hash function
with the original input and the correct expected signature test. -/
theorem existsLegacyHash_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) :
    ∃ array ptr address v u method t,
      LegacyHashEntry tx i coin hash sigToken.data keyToken.data ptr address array method v u t ∧
      t.pc = coreAMD64SignatureHashBase ∧
      signatureTest t = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, method, t, path, agreement⟩ :=
    (reachLegacyHash_of_weight weight member orderedCoins selected spent seq pk size
      same good).witness
  exact ⟨array, ptr, address, v, u, method, t, path, path.pc, agreement⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
