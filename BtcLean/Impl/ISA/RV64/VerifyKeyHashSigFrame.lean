import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigJump

/-!
  # Preserve the active RV64 stack across the signature call setup

  The two outgoing words and one result byte occupy dead interpreter
  scratch slots. The reader, both arguments and both return frames lie
  outside the writes.

  Checked claims:
  * The interpreter keeps its caller, controls and cursor at the helper entry.
  * The original two vectors remain readable with independent allocations.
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

/-- Setup changes only the two outgoing words and the result byte
in the interpreter frame. -/
theorem sigMemory_read {a : Word} {n : Nat} (m : Memory)
    (first : DisjointRead (child sp) 16 a n)
    (second : DisjointRead (child sp + 202) 1 a n) :
    readLE (sigMemory m) a n = readLE m a n := by
  unfold sigMemory sigStack sigPointer
  erw [second.read_store, (first.storeField 0 8 (by decide)).read_store,
    (first.storeField 8 8 (by decide)).read_store]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- If the three argument stores preserve the caller, they preserve
all the active loop fields, including the original control word. -/
theorem Active.sigFrameWith {ctx : LoopFrame} {items : Items} {pos count : Nat} {cursor : Word}
    (state : Active hash items array pos count cursor s ctx)
    (trace : CheckedTrace permissions s t) (regs : LoopRegs s.regs t.regs)
    (written : t.mem = sigMemory s.mem)
    (retainCaller : ∀ r, ctx.caller r s.mem → ctx.caller r t.mem) :
    Active hash items array pos count cursor t ctx := by
  have prior := state.preserved (t := ⟨t.pc, t.regs, s.mem⟩) rfl regs
  obtain ⟨r, dst, obj, caller, values⟩ := prior.caller
  have low : ∀ i : Nat, i + 8 ≤ 96 →
      readLE t.mem (child sp + 24 + word i) 8 =
      readLE s.mem (child sp + 24 + word i) 8 := by
    intro i hi
    rw [written]
    apply sigMemory_read
    all_goals exact (show DisjointRead _ _ (child sp + 24) 96 from away (by decide)).field i 8 hi
  have high : ∀ i : Nat, i + 8 ≤ 144 →
      readLE t.mem (child sp + 208 + word i) 8 =
      readLE s.mem (child sp + 208 + word i) 8 := by
    intro i hi
    rw [written]
    apply sigMemory_read
    all_goals exact (show DisjointRead _ _ (child sp + 208) 144 from away (by decide)).field i 8 hi
  obtain ⟨⟨a, b, c⟩, mask, cost, depth, policy, first, last, slots⟩ := state.control
  obtain ⟨endAt, header⟩ := state.vector
  have old := state.store
  refine ⟨state.image.trace trace, ⟨⟨(low 0 (by decide)).trans a, (low 8 (by decide)).trans b,
    (low 16 (by decide)).trans c⟩, (low 40 (by decide)).trans mask,
    (low 48 (by decide)).trans cost, (low 72 (by decide)).trans depth,
    (low 88 (by decide)).trans policy, (high 128 (by decide)).trans first,
    (high 136 (by decide)).trans last, slots.after ⟨low 24 (by decide), low 32 (by decide),
      low 56 (by decide), low 64 (by decide)⟩⟩,
    prior.baseVersion, ⟨r, dst, obj, retainCaller r caller, values⟩,
    (high 0 (by decide)).trans state.current, ⟨_, header.after ?_⟩,
    old.pos, old.fits, old.header.after ?_, old.afterReads ?_, old.reader⟩
  · intro i hi
    rw [written]
    apply sigMemory_read
    all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi
  · intro i hi
    rw [written]
    apply sigMemory_read
    all_goals exact (show DisjointRead _ _ (sp + 56) 24 from away (by decide)).field i 8 hi
  intro a k _ gap
  rw [written]
  exact sigMemory_read _ (gap _ _ (ctx.span (by decide))) (gap _ _ (ctx.span (by decide)))

/-- The checked stores permit further use of every reader slot,
both input vectors, the interpreter loop state and its caller. -/
theorem Active.sigFrame {items : Items} {pos count : Nat} {cursor : Word}
    (state : Active hash items array pos count cursor s)
    (trace : CheckedTrace permissions s t) (regs : LoopRegs s.regs t.regs)
    (written : t.mem = sigMemory s.mem) :
    Active hash items array pos count cursor t := by
  refine state.sigFrameWith trace regs written ?_
  intro r caller
  apply caller.change
  intro a fit before gap
  rw [written]
  exact sigMemory_read _ (callerAway fit before gap (by decide))
    (callerAway fit before gap (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
