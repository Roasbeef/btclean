import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyAll

/-!
  # The checked x86-64 SIGHASH_ALL return for a selected input

    The earlier comparisons are universal over their admitted returns.
  The reached version call has a response for every scratch choice.
  Every such response starts the remaining linked serialization,
  double hash and checked return to the ECDSA checker.

  Checked claims:
  * The original method-one caller reaches the digest and restores both operands.
  * The functional ECDSA test at +393 agrees with the independent Script verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

open Core.SequencePool (payload)

variable {choices : LegacyScratch} {sig pub : Script.Token} {coins : List Coin}
  {b : BtcLean.Block}

/-- The same reached checker call returns the method-one signature
digest for every writer scratch family and every admitted first reply.
The actual checker operands have the original Script verdict. -/
theorem reachLegacyAll_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sig.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sig.data pub.data ptr address array 1 v u t d ∧
        WriterVersion d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y,
            LegacyAllReturn tx i input coin hash sig.data pub.data size ptr address array choices
              v u t d ctor back call s r y ∧
            returnedTest y = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachLegacyDecision limits selected seq pk size same good).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨got, t, d, route⟩
  have eq := Option.some.inj (route.entry.reached.last.symm.trans last)
  subst got
  have bound := (seq.bounds sig (by simp)).2
  obtain ⟨ctor, back, call, entered⟩ := route.callVersion size bound
  refine ⟨t, d, ctor, back, call, route, entered, ?_⟩
  intro choices
  obtain ⟨response, all⟩ := entered.written route limits selected size bound choices.version
  refine ⟨response, ?_⟩
  intro s reply
  obtain ⟨r, y, ret⟩ :=
    (all s reply).returnAll (choices := choices) limits selected size bound good
  exact ⟨r, y, ret, ret.agrees ordered selected spent seq pk same good⟩

/-- Every choice of writer scratch has a finite route through the
ordinary digest return. The final checked RET starts at the guard
after the second Finalize, and its RAX points at the independent digest. -/
theorem existsLegacyAll_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (choices : LegacyScratch) :
    ∃ array ptr address v u t d ctor back call s r y,
      LegacyAllReturn tx i input coin hash sig.data pub.data size ptr address array choices
        v u t d ctor back call s r y ∧
      t.pc = coreAMD64SignatureHashBase ∧ r.pc = coreAMD64SignatureHashBase + 1107 ∧
      Returns permissions r (· = y) ∧ y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      ShaReply.argument y.mem (y.regs 0) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash sig.data) tx i 1).bytes ∧
      Core.CheckerFields y.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body ∧ returnedTest y = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, route, _, submit⟩ :=
    (reachLegacyAll_of_weight weight member ordered selected spent seq pk size same good
      last).witness
  obtain ⟨⟨s, reply⟩, all⟩ := submit choices
  obtain ⟨r, y, ret, check⟩ := all s reply
  obtain ⟨_, _, _, _, _, _, _, _, _, done⟩ := ret.path
  exact ⟨array, ptr, address, v, u, t, d, ctor, back, call, s, r, y, ret, route.entry.pc,
    done.pc, ret.restored.path, ret.checker.1, ret.digest, ret.fields.1, ret.fields.2, check⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
