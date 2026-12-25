import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Aligned loads from the frame in x86-64 blocks

  An aligned load through RBP reads the same words as an unaligned one. The
  tactic states the alignment as a condition of its own, so that it need
  not evaluate the address.

  Checked claims:
  * An aligned load has the same continuation as an unaligned load once
    the address passes the alignment test.
-/

namespace BtcLean.Impl.ISA.X86

open Lean Meta Elab Tactic

/-- A checked aligned load from the frame requires sixteen-byte alignment
and leaves the continuation with both loaded words. -/
theorem require_movdqaFrame (s : State) (n d : Nat) (disp : BitVec 64) (post : State → Prop) :
    requireStep (execute (.movdqaFrame d disp) n s) post = ((s.regs 5 + disp).toNat % 16 = 0 ∧
      requireStep (execute (.movdqu d (.mem false (some 5) none 0 disp)) n s) post) := by
  have same : addressOf s false (some 5) none 0 disp = s.regs 5 + disp := by
    simp [addressOf]
  simp only [execute, same]
  split <;> simp_all only [requireStep, true_and, false_and]

/-- Compute and check a block that may have an aligned load from the frame. -/
elab "x86_aligned " mapping:ident joins:num* : tactic => withMainContext do
  let cuts := joins.toList.map (·.getNat)
  applyBlock mapping cuts ``CheckedArrives ``BtcLean.Impl.ISA.X86.State.mk ``checked_arrives_block
    decodeBlock
  evalTactic (← `(tactic| assumption))
  evalTactic (← `(tactic|
    simp only [↓require_movdqaFrame, Block.pre, Block.checkedPre, Block.accessPre, Allowed,
      Need.some, Operand.permitted, Need.trivial, Need.and, requireStep, execute, byteSource,
      source, write, put_apply, resize, addressOf, Option.map, Option.getD, Option.bind, bind,
      pure, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, State.pc, State.regs,
      State.mem, State.fsBase, State.flags, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc,
      BitVec.shiftLeft_zero, Bool.false_eq_true, BitVec.reduceAdd, BitVec.reduceNeg,
      BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, true_and, and_true]))

end BtcLean.Impl.ISA.X86
