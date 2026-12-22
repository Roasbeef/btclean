import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigFrame
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualImage

/-!
  # Preparing signature arguments with a null stack entry

  Checked claims:
  * Setup preserves the caller and all vector headers through the outgoing stores.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable {hash : List UInt8} {array : Word} {t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b c : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (prior)
open Core.StackItems (Items)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- If the three argument stores preserve the caller, they preserve
all the active loop fields, including the original control word. -/
theorem VectorActive.sigFrameWith {ctx : LoopFrame} {items : Items} {pos count : Nat} {cursor
    : Word}
    (state : VectorActive hash items array pos count cursor s ctx)
    (trace : CheckedTrace permissions s t) (regs : LoopRegs s.regs t.regs)
    (written : t.mem = sigMemory s.mem)
    (retainCaller : ∀ r, ctx.caller r s.mem → ctx.caller r t.mem) :
    VectorActive hash items array pos count cursor t ctx := by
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
