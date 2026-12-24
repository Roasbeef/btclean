import BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCapacityReach

/-!
  # The short signature path through the RV64 builder

  The first push supplies a nonempty signature and the second supplies
  a key matching the commitment. The signature need not verify.

  Checked claims:
  * The helper resumes with a canonical push through length 27.
  * The same conclusion has a concrete witness from the original pair.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching unlocking pair with at most 27 signature bytes
returns from the linked builder with the exact canonical push. -/
theorem reachSignatureInline {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (short : signature.data.length ≤ 27) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t b z y u v w,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
        AtInsert signature.data array b z ∧
        AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
        AtHeader (keyHashScript hash) signature.data array b y u ∧
        AtCapacity signature.data ptr b u v ∧
        InlinePayload b.regs ptr signature.data.length v w ∧
        AtPush (keyHashScript hash) signature.data key.data ptr address array
          pushObject t b w) := by
  apply (reachSignatureCapacity seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, b, z, y, u, v, call, built, inserted, marked, head, branch⟩
  obtain ⟨w, path, result⟩ := branch.inlineReturn built inserted head (keyHashSmall size) short
  exact ⟨t, b, z, y, u, v, w, call, built, inserted, marked, head, branch, path, result⟩

/-- Every represented matching pair with a short signature has
a concrete checked path through the inline builder return. -/
theorem existsSignatureInline {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (short : signature.data.length ≤ 27) :
    ∃ ptr address array s t b z y u v w,
      AtSigCall hash signature.data key.data ptr address array s t ∧
      AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
      AtInsert signature.data array b z ∧
      AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
      AtHeader (keyHashScript hash) signature.data array b y u ∧
      AtCapacity signature.data ptr b u v ∧
      InlinePayload b.regs ptr signature.data.length v w ∧
      AtPush (keyHashScript hash) signature.data key.data ptr address array pushObject t b w :=
  (reachSignatureInline seq pk size matchKey short).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
