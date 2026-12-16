import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyDecisionReach
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingle

/-!
  # A missing-output SINGLE returns to the x86-64 checker

  Start with the selected transaction and both scripts at VerifyScript.
  All admitted replies along the earlier path reach a finite hash return.
  The returned bytes and the local operands determine the expected ECDSA
  test. The linked call to that verifier remains separate.

  Checked claims:
  * A missing-output SINGLE returns with the independent special digest.
  * A selected transaction in a weight-bounded block has a concrete
    checked hash return whose expected test agrees with Script.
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

variable {method : UInt8}

/-- Every admitted reply sequence reaches a checked return from the
linked legacy hash function for this selected missing-output SINGLE. -/
theorem reachLegacySingle (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacyDecision limits selected seq pk size same good).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨got, t, d, route⟩
  have eq := Option.some.inj (route.entry.reached.last.symm.trans last)
  subst got
  obtain ⟨y, ret⟩ := route.returnOne size (seq.bounds sigToken (by simp)).2 good single missing
  exact ⟨t, d, y, ret⟩

variable {b : BtcLean.Block} {coins : List Coin}

/-- Checking the restored operands with the returned digest gives the
selected Script verdict for every admitted prior response. -/
theorem reachLegacySingle_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y ∧ returnedTest y = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacySingle (Spend.TxLimits.of_weight weight member) selected seq pk size
    same good last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route⟩
  exact ⟨t, d, y, route, route.agrees orderedCoins selected spent seq pk size same good⟩

/-- The selected input admits a concrete route to the checker that
returns the special digest and whose expected test agrees with Script. -/
theorem existsLegacySingle_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i) :
    ∃ array ptr address v u t d y,
      LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
        method v u t d y ∧
      t.pc = coreAMD64SignatureHashBase ∧ Returns permissions t (· = y) ∧
      y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      ShaReply.argument y.mem (y.regs 0) 32 = Script.Sighash.one.bytes ∧
      returnedTest y = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, path, agreement⟩ :=
    (reachLegacySingle_of_weight weight member orderedCoins selected spent seq pk size
      same good last single missing).witness
  refine ⟨array, ptr, address, v, u, t, d, y, path, path.returns.1, path.returns.2,
    path.checker.1, ?_, agreement⟩
  rw [path.digest, Script.Sighash.legacy_single_bug _ _ single missing]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
