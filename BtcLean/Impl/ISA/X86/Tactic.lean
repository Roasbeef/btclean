import BtcLean.Impl.ISA.X86.CheckedBlock
import BtcLean.Impl.ISA.BlockTactic

/-!
  # Symbolic execution of x86-64 basic blocks

  The common block tactic checks instruction slices. The simplification
  rules expose only the state effects required by the caller.

  Checked claims:
  * An aligned vector store has the same continuation as an
    unaligned store once the address passes the alignment test.
-/

namespace BtcLean.Impl.ISA.X86

open Lean Meta Elab Tactic

/-- A checked aligned vector store requires sixteen-byte alignment
and leaves the continuation with both stored words. -/
theorem require_movaps (s : State) (n : Nat) (fs : Bool) (b i : Option Nat)
    (k : Nat) (disp : BitVec 64) (src : Nat) (post : State → Prop) :
    requireStep (execute (.movaps (.mem fs b i k disp) src) n s) post =
      ((addressOf s fs b i k disp).toNat % 16 = 0 ∧
        requireStep (execute (.movups (.mem fs b i k disp) src) n s) post) := by
  simp only [execute]
  split <;> simp_all only [requireStep, true_and, false_and]

/-- Compute and check a block at the current RIP, optionally stopping at
a listed join offset. -/
elab "x86_block " mapping:ident joins:num* : tactic => withMainContext do
  let goal := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let cuts := joins.toList.map (·.getNat)
  let ctor := ``BtcLean.Impl.ISA.X86.State.mk
  if goal.isAppOf ``CheckedArrives then
    applyBlock mapping cuts ``CheckedArrives ctor ``checked_arrives_block decodeBlock
    evalTactic (← `(tactic| assumption))
  else if goal.isAppOf ``ArrivesWith then
    applyBlock mapping cuts ``ArrivesWith ctor ``arrivesWith_block decodeBlock
    evalTactic (← `(tactic| assumption))
  else if goal.isAppOf ``RunToRet then
    applyBlock mapping cuts ``RunToRet ctor ``returns_block decodeBlock
    evalTactic (← `(tactic| assumption))
  else if goal.isAppOf ``Arrives then
    applyBlock mapping cuts ``Arrives ctor ``arrives_block decodeBlock
  else
    applyBlock mapping cuts ``Finishes ctor ``finishes_block decodeBlock
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [↓require_movaps,
      Block.pre, Block.checkedPre, Block.accessPre,
      Allowed, Need.some,
      Operand.modify, Operand.permitted, Need.trivial, Need.and, requireStep,
      execute, byteSource, source, write,
      put_apply, resize, addressOf, Flags.test, Flags.below, Flags.sign, Flags.zero, signedValue,
      Option.map, Option.getD, Option.bind, bind, pure,
      ↓reduceIte, State.pc, State.regs, State.mem, State.fsBase, State.flags,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.and_self,
      BitVec.xor_self, BitVec.shiftLeft_zero, true_and, and_true]))

end BtcLean.Impl.ISA.X86
