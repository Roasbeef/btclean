import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseExit

/-!
  # Completing the locking interpreter after key rejection

  The final CHECKSIG empties both operands and publishes one empty
  result. An execution without opcode errors returns one from
  EvalScript. The public verifier will inspect the result separately.

  Checked claims:
  * Either cause of a false decision uses the same interpreter suffix.
  * The malformed matching key reaches the original verifier with
    a null top item, the status cleared and the reader released.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A false CHECKSIG completes EvalScript on the same four-slot array,
including the operand and reader releases. -/
def FalseEval (hash signature key : List UInt8) (ptr address array : Word)
    (s out : State) : Prop :=
  array = headers 4 ∧
    ∃ z, FalseDepth hash signature key ptr address s z ∧ NormalExit hash z out

/-- The interpreter releases both operands after a false byte,
publishes an empty vector, checks the depth and returns normally. -/
def FalseOutput (hash signature key : List UInt8) (ptr address array : Word)
    (v out : State) : Prop :=
  array = headers 4 ∧ ∃ z,
    (∃ x, AtResult hash signature key ptr address (headers 4) false v ∧
      OperandsReleased signature key ptr address (headers 4) v x ∧
      CheckedTrace permissions x z ∧ Eval.Dup.LoopRegs v.regs z.regs ∧
      z.mem = falseStack v.mem ∧ z.pc = coreRV64EvalScriptBase + 508) ∧
    NormalExit hash z out

/-- The earlier key-shape failure uses the same interpreter suffix
from the actual false decision byte onward. -/
theorem FalseEval.output {out : State} (h : FalseEval hash signature key ptr address array s out) :
    ∃ v, FalseOutput hash signature key ptr address array v out := by
  obtain ⟨arr, z, depth, exit⟩ := h
  obtain ⟨_, _, v, x, _, _, result, released, steps, keep, mem⟩ := depth.path
  exact ⟨v, arr, z, ⟨x, result, released, steps, keep, mem, depth.pc⟩, exit⟩

/-- A false decision at the loop head leads to the normal EvalScript
return with the original caller and the cleared error word. -/
theorem AtResult.falseExit
    (result : AtResult hash signature key ptr address (headers 4) false v)
    (size : hash.length = 20)
    (released : OperandsReleased signature key ptr address (headers 4) v x)
    (steps : CheckedTrace permissions x z) (keep : Eval.Dup.LoopRegs v.regs z.regs)
    (mem : z.mem = falseStack v.mem) (pc : z.pc = coreRV64EvalScriptBase + 508) :
    ∃ out, NormalExit hash z out := by
  obtain ⟨_, first, last⟩ := released.path
  have image := (last.image (first.image result.active.image)).trace steps
  obtain ⟨r, caller, next⟩ := result.advanceFalse image size pc keep mem
  obtain ⟨_, _, _, _, _, alt, stop, _⟩ := result.active.control
  obtain ⟨out, ok⟩ := caller.normalExit image size next
    (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
      (away (by decide)), alt])
    (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
      (away (by decide)), stop])
    (by rw [mem]; exact falseStack_reader result.readerHeader)
  exact ⟨out, ok⟩

/-- With four slots, the interpreter takes the empty-vector branch
from any actual false decision and returns with one empty item. -/
theorem AtResult.reject (result : AtResult hash signature key ptr address (headers 4) false v)
    (size : hash.length = 20) :
    ∃ out, FalseOutput hash signature key ptr address (headers 4) v out := by
  obtain ⟨x, released⟩ := result.consume size
  obtain ⟨w, steps, pc, slot, source, _, keep, same⟩ := released.select result size
  obtain ⟨z, path, regs, mem, here⟩ :=
    result.falseDepth size released steps keep same pc slot source
  obtain ⟨out, exit⟩ := result.falseExit size released path regs mem here
  exact ⟨out, rfl, z, ⟨x, result, released, path, regs, mem, here⟩, exit⟩

/-- The depth check leads to a normal return with the empty result
still in the first slot. -/
theorem FalseDepth.exit (h : FalseDepth hash signature key ptr address s z)
    (size : hash.length = 20) :
    ∃ out, FalseEval hash signature key ptr address (headers 4) s out := by
  obtain ⟨_, _, v, _, _, _, result, released, steps, keep, mem⟩ := h.path
  obtain ⟨out, ok⟩ := result.falseExit size released steps keep mem h.pc
  exact ⟨out, rfl, z, h, ok⟩

/-- For two legal pushes with a matching malformed key, every
admitted comparison reply leads to the actual locking return. -/
theorem rejectKeyEval {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ out,
        FalseEval hash signature.data key.data ptr address array s out) := by
  apply OperandsThrough.extend (reachFalseSelected seq pk size matchKey bad)
  rintro ptr address array fresh out z call t s _ origin _ _ _ _ _
    ⟨v, a, k, test, pass, path, entry, w, selected⟩
  have arr := (origin.reuse (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2).1
  subst array
  obtain ⟨u, depth⟩ := selected.depth size
  exact ⟨v, a, k, test, pass, path, entry, depth.exit size⟩

/-- The checked execution from the rejected key to the successful
interpreter return exists for every such pair of pushes. -/
theorem existsFalseEval {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ ptr address array s out,
      FalseEval hash signature.data key.data ptr address array s out :=
  (rejectKeyEval seq pk size matchKey bad).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
