import BtcLean.Impl.ISA.X86.VerifyUnlockSigResizeReturn

/-!
  # Capacity return for the selected signature

    Keep the same capacity branch, allocator request and returned
  memory in one path. The builder has not appended the payload yet.

  Checked claims:
  * Every admitted comparison reaches the capacity return for a
    matching key and a 28 to 520 byte signature.
  * One such execution exists.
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

/-- The long-signature branch uses the measured allocation and comes
back to the same builder with a relocated header. -/
def GrownPath (array ptr address : Word) (signature key : List UInt8) (y x back : State) : Prop :=
  ∃ stub atPLT returned, PayloadCall signature ptr x stub ∧
    ResizeEntry signature stub atPLT ∧
    Allocated array ptr address signature key atPLT returned ∧
    Grew signature ptr y returned back

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All service choices for the matching key and a long signature
reach the builder with the relocated header and original input bounds. -/
theorem reachSignatureGrowth {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (large : 27 < signature.data.length) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z out y x back,
        SignatureHeader hash signature.data key.data array ptr address target u
          entry s t z out y ∧
        AtCapacity signature.data ptr y x ∧
        GrownPath array ptr address signature.data key.data y x back) := by
  apply (reachSignatureAllocated seq pk size same large).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, s, t, z, out, y, x, stub, atPLT, returned, h, cap, entered, req, a⟩
  obtain ⟨back, ret⟩ := a.grown req entered h cap size large (seq.bounds signature (by simp)).2
  exact ⟨entry, s, t, z, out, y, x, back, h, cap, stub, atPLT, returned, entered, req, a, ret⟩

/-- A matching P2PKH spend with a long signature admits an execution
up to the return of the linked capacity helper. -/
theorem existsSignatureGrowth {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (large : 27 < signature.data.length) :
    ∃ array ptr address target u entry s t z out y x back,
      SignatureHeader hash signature.data key.data array ptr address target u
        entry s t z out y ∧
      AtCapacity signature.data ptr y x ∧
      GrownPath array ptr address signature.data key.data y x back := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ :=
    (reachSignatureGrowth seq pk size same large).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
