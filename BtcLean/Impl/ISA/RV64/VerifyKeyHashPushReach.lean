import BtcLean.Impl.ISA.RV64.VerifyKeyHashExternalReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineReach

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

/-- The two storage choices share an actual builder call, the three
header encodings and the return with a canonical push. -/
structure BuiltPush (hash signature key : List UInt8) (ptr address array data : Word)
    (s t b out : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The helper was called with the exact interpreter arguments. -/
  call : VectorAtSigCall hash signature key ptr address array s t ctx
  /-- The helper supplied the original signature and an empty object. -/
  built : AtBuilder hash signature key ptr address array t b ctx
  /-- The checked header and storage decision lead to the chosen return. -/
  path : ∃ z y u v, AtInsert signature array b z ∧
    AtMarker hash signature key ptr address array b z y ∧
    AtHeader hash signature array b y u ∧ AtCapacity signature ptr b u v ∧
    ((signature.length ≤ 27 ∧ data = pushObject ∧
        InlinePayload b.regs ptr signature.length v out) ∨
      (27 < signature.length ∧ data = signatureBuffer ∧
        readLE out.mem (pushObject + 8) 4 =
          word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
        ∃ w back, AtGrowth signature key ptr address array b v w ∧
          ExternalPayload b.regs ptr (Spend.signatureHeader signature).length
            signature.length w back out))
  /-- The helper receives the canonical bytes, length and both original inputs. -/
  pushed : AtPush hash signature key ptr address array data t b out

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
    exact ⟨pushObject, t, b, out, call.toVector, built, ⟨z, y, u, v, entered, marked, head, branch,
      Or.inl ⟨short, rfl, path⟩⟩, pushed⟩
  have long := Nat.lt_of_not_ge short
  have bound := (seq.bounds signature (by simp)).2
  apply (reachSignatureGrowth seq pk size matchKey long).extend
  rintro ptr address array s _ ⟨t, b, z, y, u, v, w, call, built, entered,
    marked, head, branch, grown⟩
  obtain ⟨back, out, path⟩ := grown.write built entered head branch size long bound
  obtain ⟨pushed, capacity⟩ := path.returned built head branch grown long bound
  exact ⟨signatureBuffer, t, b, out, call.toVector, built,
    ⟨z, y, u, v, entered, marked, head, branch, Or.inr ⟨long, rfl, capacity, w, back, grown, path⟩⟩, pushed⟩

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
