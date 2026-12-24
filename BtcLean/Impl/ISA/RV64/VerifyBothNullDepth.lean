import BtcLean.Impl.ISA.RV64.VerifyBothNullConsume
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullDepth

/-!
  # The RV64 false result after consuming an empty key

  The key never owns a payload. The proof allows a single release
  for a nonempty signature and uses the actual result byte in the
  interpreter frame.

  Checked claims:
  * Publishing false reaches the loop with a singleton stack, the
    original loop registers and the original text image.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (away)
open Core.SequencePool (headers payload)

set_option maxRecDepth 65536

variable {hash xs : List UInt8} {v x w : State} {ptr : Word} {ctx : LoopFrame}

open Eval.Dup (LoopRegs)

variable [supplied : Core.CallerMemory (BitVec 64)]
/-- The checked pop and selection preserve the locking program and
the interpreter image whether the signature owns storage or not. -/
theorem ZeroKeySelectedFalse.image (h : ZeroKeySelectedFalse xs v x w)
    (image : ImageAt hash v.mem) : ImageAt hash w.mem := by
  apply ScriptImage.trace _ h.select
  have pop := h.pop
  unfold ZeroKeyRemoval at pop
  split at pop
  · exact image.trace pop
  obtain ⟨_, path, release⟩ := pop
  exact release.image (image.trace path)

/-- The checked false publication reaches the loop after the
signature and empty key have been consumed. -/
structure ZeroKeyFalseDepth (hash xs : List UInt8) (v z : State) : Prop where
  /-- Only a nonempty signature can require a service call. -/
  path : ∃ x, ZeroKeyRemoval xs v x ∧ CheckedTrace permissions x z
  /-- The caller can resume with the original loop registers. -/
  keep : LoopRegs v.regs z.regs
  /-- The first header is null and the outer stack contains one element. -/
  mem : z.mem = falseStack v.mem
  /-- No write has altered the code or the commitment in the locking script. -/
  image : ImageAt hash z.mem
  /-- The loop will next advance the opcode position. -/
  pc : z.pc = coreRV64EvalScriptBase + 508
/-- After selecting false the interpreter publishes the empty item,
checks stack depth and returns to the opcode loop. -/
theorem VectorFramedResult.zeroKeyDepth
    (entry : VectorFramedResult hash xs [] ptr 0 (headers 4) false v ctx)
    (size : hash.length = 20) (released : ZeroKeySelectedFalse xs v x w) :
    ∃ z, ZeroKeyFalseDepth hash xs v z := by
  have image := released.image entry.active.image
  obtain ⟨_, dst, _, regs⟩ := entry.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have before := released.regs
  obtain ⟨y, push, pc, pub, mem⟩ := publishFalse image size released.pc
    ((before.1 2 (by decide)).trans top) ((before.1 9 (by decide)).trans head)
    released.slot released.source released.mem entry.op
  have live := before.trans pub
  obtain ⟨_, _, _, _, _, alt, stop, _⟩ := entry.active.control
  have after := image.trace push
  obtain ⟨mapped, ex⟩ := after.interpreter size
  obtain ⟨z, check, loc, kept, next⟩ :=
    checkResultDepth (array := headers 4) (last := headers 4 + 96) mapped ex
      ((live.1 2 (by decide)).trans top) ((live.1 9 (by decide)).trans head)
      (live.2.trans entry.inverse)
      (mem.symm ▸ (falseStack_header entry.active.store.header).1)
      (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)), alt])
      (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)), stop])
  rw [← pc] at check
  exact ⟨z, ⟨x, released.pop, (released.select.trans push).trans check⟩,
    fun i hi => (kept i hi).trans (live.1 i hi), next.trans mem, after.trace check, loc⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
