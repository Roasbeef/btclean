import BtcLean.Impl.ISA.X86.VerifyUnlockSigExternalReturn

/-!
  # Canonical signature push at the matching P2PKH caller

    Both representations resume the linked signature helper at +539.
  Keep the branch, payload loop and return on one execution so later
  proofs can use the caller's actual arguments, links and capacity.

  Checked claims:
  * For matching keys both routes return the exact push of the signature.
  * The same caller reaches that return for a concrete service execution.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The matching signature call reaches its builder, chooses storage
according to the measured length and returns the full canonical push. -/
structure BuiltPush (hash signature key : List UInt8) (ptr address array data : Word)
    (target u s t done last : State) : Prop where
  /-- Both representations retain their own calls and join at the same payload loop. -/
  path : ∃ entry z out y x stub after,
    SignatureHeader hash signature key array ptr address target u entry s t z out y ∧
    AtCapacity signature ptr y x ∧ AtPayloadEnd signature data after done ∧
    ((signature.length ≤ 27 ∧ data = pushObject ∧
      PayloadCall signature ptr x stub ∧ DirectShift signature stub after) ∨
    (27 < signature.length ∧ data = signatureBuffer ∧
      readLE last.mem (pushObject + 8) 4 =
        word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
      ∃ back, GrownPath array ptr address signature key y x back ∧
        ExternalMove signature ptr back stub after))
  /-- The linked return retains both original inputs and both script objects. -/
  pushed : AtPush hash signature key ptr address array data s t done last

/-- For every admissible comparison and crypto scratch choice, a matching
key and two nonempty pushes reach the caller with the canonical push of
the complete signature, including the hash type. -/
theorem reachSignaturePush {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data s t done last,
        BuiltPush hash signature.data key.data ptr address array data target u s t done last) := by
  by_cases short : signature.data.length ≤ 27
  · apply (reachSignatureInline seq pk size same short).extend
    intro array ptr address fresh call result target invoked before u site released
    rintro ⟨entry, s, t, z, out, y, x, stub, after, done, last, h, cap, entered, shift, point, ret⟩
    exact ⟨pushObject, s, t, done, last,
      ⟨entry, z, out, y, x, stub, after, h, cap, point, Or.inl ⟨short, rfl, entered, shift⟩⟩, ret⟩
  have large := Nat.lt_of_not_ge short
  apply (reachSignatureGrowth seq pk size same large).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, s, t, z, out, y, x, back, h, cap, growth⟩
  obtain ⟨_, _, _, pushed, _, _⟩ := site.prior.1
  obtain ⟨stub, after, done, last, move, point, room, ret⟩ :=
    growth.returned h released.earlier pushed.1 size large (seq.bounds signature (by simp)).2
  exact ⟨signatureBuffer, s, t, done, last, ⟨entry, z, out, y, x, stub, after, h, cap, point,
    Or.inr ⟨large, rfl, room, back, growth, move⟩⟩, ret⟩

/-- A concrete path to the signature push exists for each such match,
independently of whether the signature verifies. -/
theorem existsSignaturePush {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data s t done last,
      BuiltPush hash signature.data key.data ptr address array data target u s t done last := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachSignaturePush seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
