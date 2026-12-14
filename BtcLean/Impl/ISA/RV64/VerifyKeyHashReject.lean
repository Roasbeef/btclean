import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureReturn
import BtcLean.Impl.ISA.Spend.KeyHashReject

/-!
  # Public RV64 Core rejection on a mismatching key hash

  The selected input supplies the signature and key. Every legal memcmp
  reply leads back through the interpreter and the verifier, including
  their two epilogues and the deletion of the remaining allocations.

  Checked claims:
  * A mismatching commitment gives the same false verdict as scriptCheck.
  * The verifier reports EQUALVERIFY and restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

open VerifySequenceFixture (regs)
open BtcLean.Script (scriptCheck)

/-- All admitted comparison replies lead to a verifier return with
the requested Boolean, error 11 and the original caller registers. -/
def Rejects (sig hash signature key : List UInt8) (verdict : Bool) : Prop :=
  OperandsThrough sig hash signature key fun ptr address array _ _ s =>
    ∃ t out, Decided hash signature key ptr address array s t ∧ EqualFailure hash t out ∧
      Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4
        [(ptr, signature), (address, key)] out (fun w =>
          w.pc = regs 1 ∧ GetOp.Restored regs w.regs ∧ w.regs 10 = (if verdict then 1 else 0) ∧
          (readLE w.mem 0x4000 4).truncate 32 = 11 ∧ Keeps live out.mem w.mem)

/-- On a mismatching key hash after two nonempty unlocking pushes,
the linked RV64 VerifyScript and the selected scriptCheck both reject. -/
theorem reject {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {signature key : Script.Token} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false ∧
      Rejects input.scriptSig.code.val hash signature.data key.data
        (scriptCheck .none coins i tx) := by
  have check := Spend.scriptCheck_keyHashReject ordered selected spent rfl pk seq size different
  refine ⟨check, ?_⟩
  rw [check]
  apply (failComparison seq pk size different).extend
  rintro ptr address array fresh out z call t s _ origin _ _ _ _ run ⟨v, back, tested, failure⟩
  exact ⟨v, back, tested, failure, failure.finish tested run.2.1 origin
    (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2 size different⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
