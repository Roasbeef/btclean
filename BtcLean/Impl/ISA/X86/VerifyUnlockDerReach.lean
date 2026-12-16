import BtcLean.Impl.ISA.X86.VerifyUnlockDerResult
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingleReach

/-!
  # Returning zero for a method-only signature on x86-64

  The supplied selected input determines each actual parser request.
  The formulation retains both checked traces and both service
  responses when the independent SEC1 parser accepts the key.

  Checked claims:
  * Every admitted earlier reply sequence reaches the same rejection.
  * A concrete verifier return to checker +432 exists, whether or
    not the key itself parses successfully.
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

variable {e q w out : State}

/-- A finite rejection uses exactly the branch selected by the key,
including the initialization call when the key parses successfully. -/
def EmptyReturn (encode : Point → Vector UInt8 64) (signature key : List UInt8)
    (y k b z : State) : Prop :=
  AtPublicParser key y k ∧ PublicReply encode k b ∧ VerifyFailed y z ∧
    ((Spend.keyParses key = false ∧ Returns permissions b (· = z)) ∨
      (Spend.keyParses key = true ∧ ∃ e w q out, AtDerEntry signature y b e ∧ AtCompact e w ∧
        CompactReply w q ∧ DerRejected y e q out ∧ Returns permissions out (· = z)))

/-- Either admitted branch gives a finite execution witness from the
same post-hash checker to the verifier's zero result. -/
theorem EmptyVerified.witness (h : EmptyVerified encode signature key y k) :
    ∃ b z, EmptyReturn encode signature key y k b z := by
  obtain ⟨entry, ⟨b, reply⟩, all⟩ := h
  rcases all b reply with ⟨bad, ret⟩ | ⟨ok, e, w, der, init, ⟨q, response⟩, run⟩
  · obtain ⟨before, z, ran, dec, step, post⟩ := ret
    exact ⟨b, z, entry, reply, post, .inl ⟨bad, before, z, ran, dec, step, rfl⟩⟩
  obtain ⟨out, failed, before, z, ran, dec, step, post⟩ := run q response
  exact ⟨b, z, entry, reply, post, .inr ⟨ok, e, w, q, out, der, init, response, failed,
    before, z, ran, dec, step, rfl⟩⟩

variable {block : BtcLean.Block} {coins : List Coin} {sigToken keyToken : Script.Token}

/-- With only a SINGLE method byte and no corresponding output, every
admitted reply sequence reaches the checked public key verifier failure.
The independent Script verdict for this same selected input is false. -/
theorem reachEmptyPublic_of_weight (encode : Point → Vector UInt8 64)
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
    (empty : sigToken.data.dropLast = []) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y k,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y ∧
        EmptyVerified encode sigToken.data keyToken.data y k ∧
        Script.scriptCheck .none coins i tx = false) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacySingle_of_weight weight member orderedCoins selected spent seq pk size
    same good last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route, agreement⟩
  obtain ⟨k, ran⟩ := route.emptyVerified size (seq.bounds sigToken (by simp)).2 good empty encode
  exact ⟨t, d, y, k, route, ran, agreement.symm.trans (route.emptyTest empty)⟩

/-- The successful or unsuccessful SEC1 parse has a concrete witness
that returns zero to the checker with the independent Script rejection. -/
theorem existsEmptyPublic_of_weight (encode : Point → Vector UInt8 64)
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
    (empty : sigToken.data.dropLast = []) :
    ∃ array ptr address v u t d y k b z,
      LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
        method v u t d y ∧
      EmptyReturn encode sigToken.data keyToken.data y k b z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 0 = 0 ∧
      Script.scriptCheck .none coins i tx = false := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, k, route, ran, verdict⟩ :=
    (reachEmptyPublic_of_weight encode weight member orderedCoins selected spent seq pk size
      same good last single missing empty).witness
  obtain ⟨b, z, finished⟩ := ran.witness
  have post := finished.2.2.1
  exact ⟨array, ptr, address, v, u, t, d, y, k, b, z, route, finished, post.site.1,
    post.result, verdict⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
