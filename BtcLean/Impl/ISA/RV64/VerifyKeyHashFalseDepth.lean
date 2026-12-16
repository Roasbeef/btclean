import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalsePublish
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseSelected

/-!
  # The depth check with one empty result

  The depth calculation reads the vector end after CHECKSIG. The null
  payload in its first slot counts as one element.

  Checked claims:
  * The checked path reaches the loop with one null item, keeping
    the execution from the rejected key and both release calls.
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
open Eval.Dup (LoopRegs)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After both operand releases the decoder reaches the loop with one
empty item. The original helper call fixes all earlier frame contents. -/
structure FalseDepth (hash signature key : List UInt8) (ptr address : Word)
    (s z : State) : Prop where
  /-- The checker and helper return before both deletes and publication. -/
  path : ∃ t u v x, BadKey hash signature key ptr address (headers 4) s t u ∧
    HelperReturned false t u v ∧ AtResult hash signature key ptr address (headers 4) false v ∧
    OperandsReleased signature key ptr address (headers 4) v x ∧
    CheckedTrace permissions x z ∧ LoopRegs v.regs z.regs ∧ z.mem = falseStack v.mem
  /-- The next instruction advances the opcode position. -/
  pc : z.pc = coreRV64EvalScriptBase + 508

/-- Publishing the empty vector leaves the main stack at depth one
and the alternate stack empty, so the interpreter resumes its loop. -/
theorem FalseSelected.depth
    (h : FalseSelected hash signature key ptr address (headers 4) s w)
    (size : hash.length = 20) :
    ∃ z, FalseDepth hash signature key ptr address s z := by
  obtain ⟨t, u, v, x, failed, ret, result, released, steps, keep, same⟩ := h.path
  obtain ⟨_, first, last⟩ := released.path
  have image := (last.image (first.image result.active.image)).trace steps
  obtain ⟨_, dst, _, regs⟩ := result.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have before := released.regs.trans keep
  obtain ⟨y, push, pc, pub, mem⟩ := publishFalse image size h.pc
    ((before.1 2 (by decide)).trans top) ((before.1 9 (by decide)).trans head)
    h.slot h.source (same.trans released.mem) result.op
  have live := before.trans pub
  obtain ⟨_, _, _, _, _, alt, stop, _⟩ := result.active.control
  obtain ⟨mapped, ex⟩ := (image.trace push).interpreter size
  obtain ⟨z, check, loc, kept, after⟩ :=
    checkResultDepth (array := headers 4) (last := headers 4 + 96) mapped ex
      ((live.1 2 (by decide)).trans top) ((live.1 9 (by decide)).trans head)
      (live.2.trans result.inverse)
      (mem.symm ▸ (falseStack_header result.active.store.header).1)
      (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)), alt])
      (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)), stop])
  rw [← pc] at check
  exact ⟨z, ⟨t, u, v, x, failed, ret, result, released, (steps.trans push).trans check,
    fun i hi => (kept i hi).trans (live.1 i hi), after.trans mem⟩, loc⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
