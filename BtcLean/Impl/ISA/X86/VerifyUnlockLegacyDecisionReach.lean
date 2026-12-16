import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyDecisionTest

/-!
  # Reaching the x86-64 legacy hash branch from VerifyScript

  Every admitted sequence of the earlier service replies reaches
  the checked input and method comparisons. The actual output
  count is consulted only on the SINGLE branch.

  Checked claims:
  * The transaction, coin and selected method determine the linked
    destination reached after the two unlocking pushes.
  * At that destination the functional test on the local copies
    agrees with the selected clear-flags Script input.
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
reaches the branch decided by the selected method and output count. -/
theorem reachLegacyDecision (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ method t d,
        LegacyDecision tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacyHash limits selected seq pk size same good).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨method, t, route⟩
  obtain ⟨d, branch⟩ := route.branch limits selected
  exact ⟨method, t, d, branch⟩

variable {b : BtcLean.Block} {coins : List Coin}

/-- The checker fields and expected local ECDSA test agree with the
selected clear-flags Script input for every admitted prior response. -/
theorem reachLegacyDecision_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ method t d,
        LegacyDecision tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d ∧ decisionTest d = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacyDecision (Spend.TxLimits.of_weight weight member) selected seq pk size
    same good).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨method, t, d, route⟩
  exact ⟨method, t, d, route, route.agrees weight member orderedCoins selected spent seq pk
    size same good⟩

/-- A concrete route from the two scripts reaches the exact hash
branch with the original input and the correct expected signature test. -/
theorem existsLegacyDecision_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) :
    ∃ array ptr address v u method t d,
      LegacyDecision tx i coin hash sigToken.data keyToken.data ptr address array method v u t d ∧
      sigToken.data.getLast? = some method ∧
      d.pc = coreAMD64SignatureHashBase +
        (if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
          then 2143 else 171) ∧
      decisionTest d = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, method, t, d, path, agreement⟩ :=
    (reachLegacyDecision_of_weight weight member orderedCoins selected spent seq pk size
      same good).witness
  exact ⟨array, ptr, address, v, u, method, t, d, path, path.entry.reached.last,
    path.choice.pc, agreement⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
