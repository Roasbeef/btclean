import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestReach
import BtcLean.Impl.ISA.X86.VerifyUnlockAllRejection

/-!
  # The regular signature parsing failure

  The hash return resumes the checker with its original key
  and the signature bytes before the method.

  Checked claims:
  * An unparseable key or empty DER reaches the public false result.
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
  {sign pub : Script.Token} {coins : List Coin} {method : UInt8}

/-- A parser failure gives a verifier result from the actual
key and signature bytes at the end of the hash return. -/
theorem LegacyHashReturn.rejectRegularParser {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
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

/-- A regular digest flows into a parser failure and a checked
public rejection for each original comparison and scratch family. -/
def RejectsRegular (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat) (input : TxIn)
    (coin : Coin) (hash : List UInt8) (sign pub : Script.Token) (method : UInt8)
    (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  verdict = false ∧ tx.body.inputs.val[i]? = some input ∧ ∃ size : hash.length = 20,
    ComparedThrough input.scriptSig.code.val hash sign.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sign.data pub.data ptr address array method v u t d ∧
        ModeVersion method d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y k,
            LegacyRegularReturn tx i coin hash sign.data pub.data method size ptr address array
              choices v u t d ctor back call s r y ∧
            returnedTest y = verdict ∧
            EmptyVerified encode sign.data pub.data y k ∧
            PublicAfter hash sign.data pub.data ptr address array method v u t y verdict true)

/-- A recognized but unparsable key or a signature with no bytes
before the signing method makes both the public verifier and Script reject. -/
theorem rejectRegular_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (rejected : Spend.keyParses pub.data = false ∨ sign.data.dropLast = []) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsRegular encode tx i input coin hash sign pub method
        (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have failed := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (rejected.imp_right (fun empty => by rw [empty]; decide))
  refine ⟨failed, failed, selected, size, ?_⟩
  apply (reachLegacyRegular_of_weight weight member ordered selected spent seq pk size same
    shape last regular).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨t, d, ctor, back, call, decision, entered, replies⟩
  refine ⟨t, d, ctor, back, call, decision, entered, ?_⟩
  intro choices
  obtain ⟨available, all⟩ := replies choices
  refine ⟨available, ?_⟩
  intro s reply
  obtain ⟨r, y, route, agree⟩ := all s reply
  have bound := (seq.bounds sign (by simp)).2
  have resumed := route.resume
  obtain ⟨k, parsed⟩ := resumed.rejectRegularParser size bound shape rejected encode
  exact ⟨r, y, k, route, agree, parsed,
    resumed.publicAfter site.prior size bound shape _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
