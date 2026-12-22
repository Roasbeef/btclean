import BtcLean.Impl.ISA.RV64.VerifyKeyHashFramedDepth

/-!
  # One true CHECKSIG result at the RV64 depth check

  The trace from CHECKSIG crosses two operand deletions and one
  allocation. The real depth computation then sees one main stack
  item and an empty alternate stack.

  Checked claims:
  * The selected true vector reaches the loop after a checked depth test.
  * The instruction image survives all three allocation service boundaries.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original verifier result fixes both input vectors, the
released storage, the new byte and the loop state after publication. -/
structure TrueDepth (hash signature key : List UInt8) (ptr address : Word) (v z : State) :
    Prop where
  /-- The reached helper writes a true byte. -/
  result : AtResult hash signature key ptr address (headers 4) true v
  /-- Both deletions precede a fresh allocation followed by checked publication. -/
  path : ∃ x w t, OperandsReleased signature key ptr address (headers 4) v x ∧
    CheckedTrace permissions x w ∧
    ResultAllocation (retained ptr address (headers 4) signature key) w t ∧
    CheckedTrace permissions t z
  /-- The loop continues at the position check. -/
  pc : z.pc = coreRV64EvalScriptBase + 508
  /-- The loop registers survive the complete sequence. -/
  kept : LoopRegs v.regs z.regs
  /-- The stack now contains the copied Boolean. -/
  mem : z.mem = trueStack v.mem

/-- Publishing the true item reaches the position check under the original flags. -/
theorem FramedResult.trueDepthWith {ctx : LoopFrame}
    (result : FramedResult hash signature key ptr address (headers 4) true v ctx)
    (size : hash.length = 20)
    (space : Core.Heap.Fresh (retained ptr address (headers 4) signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1) :
    ∃ z, FramedDepth hash signature key ptr address v z ctx := by
  obtain ⟨x, released⟩ := result.consumeWith size
  obtain ⟨w, steps, here, slot, source, _, keep, same⟩ := released.selectWith result size
  obtain ⟨_, first, last⟩ := released.path
  have image := (last.image (first.image result.active.image)).trace steps
  obtain ⟨_, dst, _, regs⟩ := result.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have before := released.regs.trans keep
  have base := (before.1 2 (by decide)).trans top
  obtain ⟨t, alloc⟩ := allocateTrueResult image size here base slot source space
  obtain ⟨y, push, pc, pub, mem⟩ := alloc.publish image size base
    ((before.1 9 (by decide)).trans head) (same.trans released.mem) result.op
  have live := before.trans pub
  obtain ⟨_, _, _, _, _, alt, stop, _⟩ := result.active.control
  obtain ⟨mapped, ex⟩ := ((alloc.image image).trace push).interpreter size
  obtain ⟨z, check, loc, kept, after⟩ :=
    checkResultDepth (array := headers 4) (last := headers 4 + 96) mapped ex
      ((live.1 2 (by decide)).trans top) ((live.1 9 (by decide)).trans head)
      (live.2.trans result.inverse)
      (mem.symm ▸ (trueStack_header result.active.store.header).1)
      (by rw [mem, trueStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)) (away (by decide)), alt])
      (by rw [mem, trueStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)) (away (by decide)), stop])
  rw [← pc] at check
  exact ⟨z, result, ⟨x, w, t, released, steps, alloc, push.trans check⟩, loc,
    fun i hi => (kept i hi).trans (live.1 i hi), after.trans mem⟩

/-- The actual true byte selects the allocation, header stores, byte
copy and depth check before the loop resumes. -/
theorem AtResult.trueDepth (result : AtResult hash signature key ptr address (headers 4) true v)
    (size : hash.length = 20)
    (space : Core.Heap.Fresh (retained ptr address (headers 4) signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1) :
    ∃ z, TrueDepth hash signature key ptr address v z := by
  obtain ⟨z, depth⟩ := result.framed.trueDepthWith size space
  exact ⟨z, result, depth.path, depth.pc, depth.kept, depth.mem⟩

/-- Both deletions and the allocation preserve the original image
through the return to the position test. -/
theorem TrueDepth.image (h : TrueDepth hash signature key ptr address v z) :
    ImageAt hash z.mem := by
  obtain ⟨x, w, t, released, steps, alloc, tail⟩ := h.path
  obtain ⟨_, first, last⟩ := released.path
  have state := (last.image (first.image h.result.active.image)).trace steps
  exact (alloc.image state).trace tail

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
