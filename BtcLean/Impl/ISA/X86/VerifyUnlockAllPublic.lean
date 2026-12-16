import BtcLean.Impl.ISA.X86.VerifyUnlockAllResume
import BtcLean.Impl.ISA.X86.VerifyUnlockPairReach

/-!
  # A public verdict after ordinary P2PKH hashing

  The writer receives a separate scratch choice for every nested call.
  The first response and each admitted cryptographic reply continue
  from the same checked comparison and original input.

  Checked claims:
  * The reached public return agrees with Script for either ECDSA result.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Eval.LegacyHash

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool}

/-- The original locking-script comparison reaches the serializer,
the verifier and the public return with the indicated result. -/
def PublicAll (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  ∃ size : hash.length = 20,
    ComparedThrough input.scriptSig.code.val hash sign.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sign.data pub.data ptr address array 1 v u t d ∧
        WriterVersion d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y k,
            LegacyAllReturn tx i input coin hash sign.data pub.data size ptr address array choices
              v u t d ctor back call s r y ∧
            returnedTest y = verdict ∧
            PairChecked encode sig sign.data pub.data left right y k ∧
            AfterPair encode sig pub.data left right y verdict ∧
            (∃ z, VerifiedTrace encode sig sign.data pub.data left right y k z verdict) ∧
            PublicAfter hash sign.data pub.data ptr address array 1 v u t y verdict true)

/-- For a matching parsed key and two full-width in-range fields
that start with a nonzero byte, the ordinary method-one path reaches
the checked public result for every admitted family of replies. -/
theorem reachPublicAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicAll encode sig tx i input coin hash sign pub left right
      (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  refine ⟨size, ?_⟩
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
  obtain ⟨k, checked⟩ := resumed.parsePair size bound shape good pair first second lo hi rep
  have suffix := resumed.afterPair rep size shape pair
  rw [agree] at suffix
  exact ⟨r, y, k, route, agree, checked, suffix, checked.verified suffix,
    resumed.publicAfter site.prior size bound shape _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
