import BtcLean.Impl.ISA.RV64.VerifyKeyHashExternalReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineReach
import BtcLean.Impl.ISA.RV64.VerifyScriptPush

/-!
  # A complete signature push from the original RV64 unlocking script

  Storage is a consequence of the original lengths. The caller supplies
  neither the encoded signature nor a choice of memory representation.

  Checked claims:
  * All matching two-push spends reach the helper with the canonical script.
  * The first allocated length is 28 and the last supported length is 520.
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

open Core.SequencePool (signatureBuffer)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The P2PKH interpreter path together with the returned signature push. -/
structure BuiltPush (hash signature key : List UInt8) (ptr address array data : Word)
    (s t b out : State) (ctx : LoopFrame := plainLoop) : Prop extends
    ScriptPush (keyHashScript hash) signature key ptr address array data t b out ctx where
  /-- The helper was called with the exact interpreter arguments. -/
  call : VectorAtSigCall hash signature key ptr address array s t ctx
  /-- The locking script names a hash of 20 bytes, so its script code is stored inline. -/
  size : hash.length = 20

/-- Every matching unlocking pair returns from the builder with a
canonical push of the entire signature, including the hash type. -/
theorem reachSignaturePush {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ data t b out,
        BuiltPush hash signature.data key.data ptr address array data s t b out) := by
  by_cases short : signature.data.length ≤ 27
  · apply (reachSignatureInline seq pk size matchKey short).extend
    rintro ptr address array s _ ⟨t, b, z, y, u, v, out, call, built, entered,
      marked, head, branch, path, pushed⟩
    exact ⟨pushObject, t, b, out, ⟨built, ⟨z, y, u, v, entered, marked, head, branch,
      Or.inl ⟨short, rfl, path⟩⟩, pushed⟩, call.toVector, size⟩
  have long := Nat.lt_of_not_ge short
  have bound := (seq.bounds signature (by simp)).2
  apply (reachSignatureGrowth seq pk size matchKey long).extend
  rintro ptr address array s _ ⟨t, b, z, y, u, v, w, call, built, entered,
    marked, head, branch, grown⟩
  obtain ⟨back, out, path⟩ := grown.write built entered head branch (keyHashSmall size) long bound
  obtain ⟨pushed, capacity⟩ := path.returned built head branch grown long bound
  exact ⟨signatureBuffer, t, b, out, ⟨built, ⟨z, y, u, v, entered, marked, head, branch,
    Or.inr ⟨long, rfl, capacity, w, back, grown, path⟩⟩, pushed⟩, call.toVector, size⟩

/-- Every represented pair with a matching key has a finite checked
builder return, independently of the signature's validity. -/
theorem existsSignaturePush {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s data t b out,
      BuiltPush hash signature.data key.data ptr address array data s t b out :=
  (reachSignaturePush seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
