import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerAllocated

/-!
  # A matched key reaches the RV64 signature copy

  This continuation starts with the two original pushes. In particular,
  the signature allocation uses the live set from those pushes and the
  key copy uses the second vector in the same verifier invocation.

  Checked claims:
  * Every matching, well-sized key reaches the reload of the signature
    vector after copying the key and allocating the full signature.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every matching, well-sized key reaches the linked checker,
passes both tag tests and obtains the full signature allocation. -/
theorem reachSignatureAllocation {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t w u,
        AtChecker hash signature.data key.data ptr address array s t w ∧
        CheckerAllocated hash signature.data key.data ptr address array t.regs w u) := by
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  apply (reachChecker seq pk size matchKey).withSpace bound (seq.bounds key (by simp)).2
  rintro ptr address array s space ⟨t, w, h⟩
  obtain ⟨u, content⟩ := h.allocateSignature size good space pos bound
  exact ⟨t, w, u, h, content⟩

/-- The actual key and signature give a concrete run to the
allocation return without a separate placement hypothesis. -/
theorem existsSignatureAllocation {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    ∃ ptr address array s t w u,
      AtChecker hash signature.data key.data ptr address array s t w ∧
      CheckerAllocated hash signature.data key.data ptr address array t.regs w u :=
  (reachSignatureAllocation seq pk size matchKey good).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
