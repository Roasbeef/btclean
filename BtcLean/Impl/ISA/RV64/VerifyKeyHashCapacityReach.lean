import BtcLean.Impl.ISA.RV64.VerifyKeyHashAtCapacity
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderReach

/-!
  # The RV64 storage decision for a matching key

  The builder reads the actual signature and the completed header from
  its caller. No assumption on the signature bytes selects the path.

  Checked claims:
  * Every matching pair reaches the capacity branch for its push length.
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

/-- Every matching key pair reaches the storage decision made by the
linked builder for the whole canonical push. -/
theorem reachSignatureCapacity {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t b z y u v,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
        AtInsert signature.data array b z ∧
        AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
        AtHeader (keyHashScript hash) signature.data array b y u ∧
        AtCapacity signature.data ptr b u v) := by
  apply (reachSignatureHeader seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, b, z, y, u, call, built, inserted, marked, head⟩
  obtain ⟨v, branch⟩ := head.capacity built (keyHashSmall size) (seq.bounds signature (by simp)).2
  exact ⟨t, b, z, y, u, v, call, built, inserted, marked, head, branch⟩

/-- Every matching pair has a concrete path to the payload branch
regardless of signature validity. -/
theorem existsSignatureCapacity {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s t b z y u v,
      AtSigCall hash signature.data key.data ptr address array s t ∧
      AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
      AtInsert signature.data array b z ∧
      AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
      AtHeader (keyHashScript hash) signature.data array b y u ∧
      AtCapacity signature.data ptr b u v :=
  (reachSignatureCapacity seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
