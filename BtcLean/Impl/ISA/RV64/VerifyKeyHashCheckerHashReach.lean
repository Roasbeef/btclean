import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerHashEntry

/-!
  # The matching RV64 spend reaches the signature hash call

  This is a call-site theorem. The actual caller memory supplies the
  transaction pointer, index and cache. Identifying those reads with
  the selected transaction requires the loaded checker fields.

  Checked claims:
  * The two nonempty pushes and a well-sized matching key give a checked
    run through the linked call with the original trailing hash mode.
  * The local vector contains precisely the remaining signature bytes.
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

variable {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller's two pushes reach the linked signature hash entry with the
mode from the actual signature, including a one-byte signature. -/
theorem reachSignatureHash {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t w u v out,
        AtChecker hash signature.data key.data ptr address array s t w ∧
        CheckerAllocated hash signature.data key.data ptr address array t.regs w u ∧
        CheckerTransferred hash signature.data key.data ptr address array t.regs w.regs u v ∧
        AtSignatureHash hash signature.data key.data ptr address array t.regs w.regs
          method v out) := by
  apply (reachSignatureAllocation seq pk size matchKey good).extend
  rintro ptr address array s _ ⟨t, w, u, checker, allocated⟩
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  have allowed := keyCopyLength good
  have keyBound : key.data.length ≤ 65 := by omega
  obtain ⟨v, copied⟩ := allocated.transfer checker.args size pos bound keyBound
  obtain ⟨out, done⟩ := copied.callHash checker.args size last pos bound keyBound
  exact ⟨t, w, u, v, out, checker, allocated, copied, done⟩

/-- The concrete signature hash entry reads the exact mode byte and
retains the original signature prefix and the shortened vector header. -/
theorem existsSignatureHash {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method) :
    ∃ ptr address array s t w u v out,
      AtChecker hash signature.data key.data ptr address array s t w ∧
      CheckerAllocated hash signature.data key.data ptr address array t.regs w u ∧
      CheckerTransferred hash signature.data key.data ptr address array t.regs w.regs u v ∧
      AtSignatureHash hash signature.data key.data ptr address array t.regs w.regs method v out :=
  (reachSignatureHash seq pk size matchKey good last).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
