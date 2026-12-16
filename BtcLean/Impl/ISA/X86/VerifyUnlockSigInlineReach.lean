import BtcLean.Impl.ISA.X86.VerifyUnlockSigPushed

/-!
  # An inline signature push from the matching key-hash caller

    Signatures of one through twenty-seven bytes leave the complete
  push inside the builder's 28-byte directly stored region. No heap
  allocation is needed by this insertion. The quantified service
  choices concern earlier execution of the interpreter.

  Checked claims:
  * Every admitted execution returns the actual signature push.
  * At least one such execution exists for the selected scripts.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A match and a signature of at most twenty-seven bytes reach
EvalChecksig +539 with the exact inline push for all earlier service choices. -/
theorem reachSignatureInline {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (short : signature.data.length ≤ 27) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z out y x stub back done last,
        SignatureHeader hash signature.data key.data array ptr address target u
          entry s t z out y ∧
        AtCapacity signature.data ptr y x ∧ PayloadCall signature.data ptr x stub ∧
        DirectShift signature.data stub back ∧ AtPayloadEnd signature.data pushObject back done ∧
        AtPush hash signature.data key.data ptr address array pushObject s t done last) := by
  apply (reachSignatureCapacity seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, s, t, z, out, y, x, stub, h, cap, entered⟩
  obtain ⟨back, shift⟩ := entered.inlineShift h cap size short
  obtain ⟨done, last, point, ret⟩ :=
    shift.returned entered h cap size (seq.bounds signature (by simp)).1 short
  exact ⟨entry, s, t, z, out, y, x, stub, back, done, last, h, cap, entered, shift, point, ret⟩

/-- The matching pair admits a concrete execution reaching the builder's
return with the encoded signature and both original inputs. -/
theorem existsSignatureInline {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (short : signature.data.length ≤ 27) :
    ∃ array ptr address target u entry s t z out y x stub back done last,
      SignatureHeader hash signature.data key.data array ptr address target u
        entry s t z out y ∧
      AtCapacity signature.data ptr y x ∧ PayloadCall signature.data ptr x stub ∧
      DirectShift signature.data stub back ∧ AtPayloadEnd signature.data pushObject back done ∧
      AtPush hash signature.data key.data ptr address array pushObject s t done last := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ :=
    (reachSignatureInline seq pk size same short).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
