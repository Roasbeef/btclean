import BtcLean.Impl.ISA.X86.VerifyUnlockParserFailure
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingleReach

/-!
  # Selected public key rejection through the x86-64 verifier

  A recognized SEC1 tag and length suffice to reach the public key
  parser. If the full SEC1 key fails to parse, the verifier returns
  zero for every permitted reply. The matching input's Script verdict
  is false for the same reason, independently of the signature bytes.

  Checked claims:
  * After every admitted earlier response, the key call has a reply
    and all its replies lead to the checked zero return.
  * These conditions admit a finite concrete witness from the
    selected missing-output SINGLE to checker +432.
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

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

/-- A failed SEC1 key makes the functional test false for every
returned hash and every signature vector. -/
theorem LegacyHashReturn.failedKeyTest
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (shape : Spend.HasKeyShape key) (bad : Spend.keyParses key = false) :
    returnedTest y = false := by
  rw [returnedTest, Core.Legacy.Readback.resultTest,
    Core.Legacy.Readback.readLocalKey shape h.keyBytes]
  exact Spend.verifyEncoded_of_failed_parse (.inl bad)

variable {block : BtcLean.Block} {coins : List Coin} {sigToken keyToken : Script.Token}

/-- A missing-output SINGLE with a recognized but invalid key reaches
the SEC1 request. Every response returns zero to the checker and the
independent Script verdict is false for this same input. -/
theorem reachFailedPublic_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (bad : Spend.keyParses keyToken.data = false) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y k,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y ∧
        AtPublicParser keyToken.data y k ∧ (∃ b, PublicReply encode k b) ∧
        (∀ b, PublicReply encode k b → Returns permissions b (VerifyFailed y)) ∧
        Script.scriptCheck .none coins i tx = false) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacySingle_of_weight weight member orderedCoins selected spent seq pk size
    same good last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route, agreement⟩
  obtain ⟨k, ran⟩ := route.publicParser size good
  exact ⟨t, d, y, k, route, ran, ran.request.reply encode,
    fun _ reply => ran.failed route.memory.source size reply bad,
    agreement.symm.trans (route.failedKeyTest good bad)⟩

/-- The selected failed key admits an actual parser reply and a
checked zero return to checker +432 with the same Script rejection. -/
theorem existsFailedPublic_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (bad : Spend.keyParses keyToken.data = false) :
    ∃ array ptr address v u t d y k b z,
      LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
        method v u t d y ∧
      AtPublicParser keyToken.data y k ∧ PublicReply encode k b ∧
      Returns permissions b (· = z) ∧ VerifyFailed y z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 0 = 0 ∧
      Script.scriptCheck .none coins i tx = false := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, k, route, ran, ⟨b, reply⟩, all, verdict⟩ :=
    (reachFailedPublic_of_weight encode weight member orderedCoins selected spent seq pk size
      same good last single missing bad).witness
  obtain ⟨before, z, steps, dec, step, failed⟩ := all b reply
  exact ⟨array, ptr, address, v, u, t, d, y, k, b, z, route, ran, reply,
    ⟨before, z, steps, dec, step, rfl⟩, failed, failed.site.1, failed.result, verdict⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
