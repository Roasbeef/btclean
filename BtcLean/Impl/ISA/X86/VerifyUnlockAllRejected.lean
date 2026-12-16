import BtcLean.Impl.ISA.X86.VerifyUnlockAllResume
import BtcLean.Impl.ISA.X86.VerifyUnlockPairReach
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReach
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # Rejection after ordinary signature hashing

  A failed SEC1 parse returns immediately. If the public key parses
  and the signature contains only its method byte, the checked DER
  parser initializes the result and rejects the empty payload.
  Both paths preserve the actual checker and its call to the serializer.

  Checked claims:
  * Either parser failure supplies a verifier request and a reply.
  * All admitted scratch and parser replies lead to the matching public return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool}

/-- Every permitted reply uses the key parser's actual result. The
DER initializer is needed only if that key parsed successfully. -/
theorem LegacyHashReturn.rejectParser {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array 1
      v u t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key)
    (rejected : Spend.keyParses key = false ∨ signature.dropLast = [])
    (encode : Point → Vector UInt8 64) :
    ∃ k, EmptyVerified encode signature key y k := by
  let _ := Core.Legacy.caller tx i coin
  rcases rejected with bad | empty
  · obtain ⟨k, request⟩ := h.publicParser size shape
    exact ⟨k, request, request.request.reply encode, fun _ reply =>
      .inl ⟨bad, request.failed h.memory.source size reply bad⟩⟩
  exact h.emptyVerified size bound shape empty encode

/-- A method-one digest flows into a parser failure and a checked
public rejection for each original comparison and scratch family. -/
def RejectsAll (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat) (input : TxIn)
    (coin : Coin) (hash : List UInt8) (sign pub : Script.Token) (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  verdict = false ∧ ∃ size : hash.length = 20,
    ComparedThrough input.scriptSig.code.val hash sign.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sign.data pub.data ptr address array 1 v u t d ∧
        WriterVersion d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y k,
            LegacyAllReturn tx i input coin hash sign.data pub.data size ptr address array choices
              v u t d ctor back call s r y ∧
            returnedTest y = verdict ∧
            EmptyVerified encode sign.data pub.data y k ∧
            PublicAfter hash sign.data pub.data ptr address array 1 v u t y verdict true)

/-- A recognized but unparsable key or a signature with no bytes
before method one makes both the public verifier and Script reject. -/
theorem rejectAll_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data)
    (last : sign.data.getLast? = some 1)
    (rejected : Spend.keyParses pub.data = false ∨ sign.data.dropLast = []) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsAll encode tx i input coin hash sign pub (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have failed := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (rejected.imp_right (fun empty => by rw [empty]; decide))
  refine ⟨failed, failed, size, ?_⟩
  apply (reachLegacyAll_of_weight weight member ordered selected spent seq pk size same
    shape last).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨t, d, ctor, back, call, decision, entered, replies⟩
  refine ⟨t, d, ctor, back, call, decision, entered, ?_⟩
  intro choices
  obtain ⟨available, all⟩ := replies choices
  refine ⟨available, ?_⟩
  intro s reply
  obtain ⟨r, y, route, agree⟩ := all s reply
  have bound := (seq.bounds sign (by simp)).2
  have resumed := route.resume bound
  obtain ⟨k, parsed⟩ := resumed.rejectParser size bound shape rejected encode
  exact ⟨r, y, k, route, agree, parsed,
    resumed.publicAfter site.prior size bound shape _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
