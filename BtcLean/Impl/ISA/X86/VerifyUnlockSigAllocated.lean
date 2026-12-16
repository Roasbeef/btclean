import BtcLean.Impl.ISA.X86.VerifyUnlockSigAllocation

/-!
  # A successful external allocation on the matching key path

    The outgoing request and the earlier stack are obtained from the
  same run. The allocation service cannot be called until the checked
  direct-to-indirect transfer has reached the installed slot.

  Checked claims:
  * Every admitted matching path with a signature of 28 to 520 bytes
    returns from malloc with a fresh RAX and the measured capacity.
  * At least one such path exists.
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

/-- All earlier service choices reach the first successful malloc for
a signature that does not fit inline. The actual two saved payloads,
array, caller and reader are separate from the returned buffer. -/
theorem reachSignatureAllocated {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (large : 27 < signature.data.length) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z out y x stub atPLT returned,
        SignatureHeader hash signature.data key.data array ptr address target u
          entry s t z out y ∧
        AtCapacity signature.data ptr y x ∧ PayloadCall signature.data ptr x stub ∧
        ResizeEntry signature.data stub atPLT ∧
        Allocated array ptr address signature.data key.data atPLT returned) := by
  apply (reachSignatureCapacity seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, s, t, z, out, y, x, stub, h, cap, entered⟩
  have limit := (seq.bounds signature (by simp)).2
  obtain ⟨atPLT, req⟩ := entered.requestMalloc h cap size large limit
  obtain ⟨_, _, _, pushed, _, _⟩ := site.prior.1
  obtain ⟨returned, alloc⟩ := req.allocate released.earlier pushed.1 large limit
  exact ⟨entry, s, t, z, out, y, x, stub, atPLT, returned, h, cap, entered, req, alloc⟩

/-- A matching key and a signature that exceeds the inline capacity
admit a concrete execution through the resolved allocation response. -/
theorem existsSignatureAllocated {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (large : 27 < signature.data.length) :
    ∃ array ptr address target u entry s t z out y x stub atPLT returned,
      SignatureHeader hash signature.data key.data array ptr address target u
        entry s t z out y ∧
      AtCapacity signature.data ptr y x ∧ PayloadCall signature.data ptr x stub ∧
      ResizeEntry signature.data stub atPLT ∧
      Allocated array ptr address signature.data key.data atPLT returned := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ :=
    (reachSignatureAllocated seq pk size same large).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
