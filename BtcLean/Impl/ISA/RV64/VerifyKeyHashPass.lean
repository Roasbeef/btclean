import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopDepth

/-!
  # A matching RV64 commitment resumes the locking script

  The slot, saved link, helper and deletion are part of the path. Both
  stack limits and the original selected items survive the continuation.

  Checked claims:
  * All legal equality replies take the same successful path for a matching key.
  * Control returns to the loop with exactly the two original items.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching comparison crosses popstack and its sized delete
before the two-item limit check resumes the interpreter. -/
def EqualSuccess (hash signature key : List UInt8) (ptr address array : Word)
    (t v : State) (ctx : LoopFrame := plainLoop) : Prop :=
  (∃ u, DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u ∧
    CheckedTrace permissions u v) ∧
  v.pc = coreRV64EvalScriptBase + 508 ∧
  Active hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) v ctx

/-- For a matching key, every admitted comparison result leads
through the linked popstack and deletion to the next position test. -/
theorem passComparison {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array _ _ s =>
        ∃ t v, Decided hash signature.data key.data ptr address array s t ∧
          EqualSuccess hash signature.data key.data ptr address array t v) := by
  apply (branchCaller seq pk size).extend
  rintro ptr address array fresh out z call w s _ origin _ _ _ _ run ⟨t, test, _⟩
  obtain ⟨u, drop, pc, _, regs, written⟩ := test.release run.2.1 size matchKey
  have state := test.active run.2.1 origin (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2 drop regs written
  have ⟨_, _, _, _, inv, _⟩ := test
  obtain ⟨v, path, dest, live⟩ := state.afterPop pc size (regs.2.trans inv)
  exact ⟨t, v, test, ⟨u, drop, path⟩, dest, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
