import BtcLean.Impl.ISA.RV64.Block
import BtcLean.Impl.ISA.BlockTactic

/-!
  # Automatic RV64 block execution

  The tactic computes a candidate block from the goal PC and the mapping
  hypothesis. The kernel rechecks the block by definitional equality in
  `finishes_block`, `finishesC_block` or `arrives_block`. No result of the
  tactic evaluator appears as an axiom.
-/

namespace BtcLean.Impl.ISA.RV64

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV

private theorem put_zero (r : Nat → Word) (v : Word) : put r 0 v = r := rfl
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- Execute up to the next control transfer, store or listed join offset.
The mapping supplies the linked image. The goal supplies the starting PC. -/
elab "rv_block " mapping:ident joins:num* : tactic => withMainContext do
  let goal := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let cuts := joins.toList.map (·.getNat)
  let ctor := ``BtcLean.Impl.Btcd.RiscV.State.mk
  if goal.isAppOf ``Arrives then
    applyBlock mapping cuts ``Arrives ctor ``arrives_block decodeBlock
  else if goal.isAppOf ``FinishesC then
    applyBlock mapping cuts ``FinishesC ctor ``finishesC_block compactBlock
  else
    applyBlock mapping cuts ``Finishes ctor ``finishes_block decodeBlock
  evalTactic (← `(tactic| decide))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Block.pre, execute, reg, put_apply,
      ↓reduceIte, State.pc, State.regs, State.mem, addZero, zeroAdd, BitVec.add_assoc]))
  -- The return proofs inspect the whole register file. Intermediate blocks
  -- need only put_apply. Rewriting a nested function at every jump can
  -- exhaust kernel memory even when the next block reads only one register.
  unless goal.isAppOf ``Arrives do
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [put_zero]))

end BtcLean.Impl.ISA.RV64
