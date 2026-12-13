import BtcLean.Impl.ISA.RV64.Path
import BtcLean.Impl.ISA.BlockTactic

/-!
  # Automatic RV64 block execution

  The tactic computes a candidate block from the goal PC and the mapping
  hypothesis. The kernel rechecks the block by definitional equality in
  the chosen return or intermediate path rule, including `arrivesWith_block`.
  No result of the tactic evaluator appears as an axiom.
-/

namespace BtcLean.Impl.ISA.RV64

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- Execute up to the next control transfer, store or listed join offset.
The mapping supplies the linked image. The goal supplies the starting PC. -/
elab "rv_block " mapping:ident joins:num* : tactic => withMainContext do
  let goal := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let cuts := joins.toList.map (·.getNat)
  let ctor := ``BtcLean.Impl.Btcd.RiscV.State.mk
  let withAccess := goal.isAppOf ``RunToRet || goal.isAppOf ``RunToRetC ||
    goal.isAppOf ``ArrivesWith
  if goal.isAppOf ``ArrivesWith then
    applyBlock mapping cuts ``ArrivesWith ctor ``arrivesWith_block decodeBlock
  else if goal.isAppOf ``CheckedArrives then
    applyBlock mapping cuts ``CheckedArrives ctor ``checked_arrives_block decodeBlock
  else if goal.isAppOf ``RunToRet then
    applyBlock mapping cuts ``RunToRet ctor ``returns_block decodeBlock
  else if goal.isAppOf ``RunToRetC then
    applyBlock mapping cuts ``RunToRetC ctor ``returnsC_block compactBlock
  else if goal.isAppOf ``Arrives then
    applyBlock mapping cuts ``Arrives ctor ``arrives_block decodeBlock
  else if goal.isAppOf ``FinishesC then
    applyBlock mapping cuts ``FinishesC ctor ``finishesC_block compactBlock
  else
    applyBlock mapping cuts ``Finishes ctor ``finishes_block decodeBlock
  evalTactic (← `(tactic| decide))
  if withAccess then
    evalTactic (← `(tactic| decide))
  if withAccess || goal.isAppOf ``CheckedArrives then
    evalTactic (← `(tactic| assumption))
    -- Discharge register-only guards without changing the original postconditions.
    evalTactic (← `(tactic|
      simp (config := { decide := true }) only [Block.checkedPre, Allowed, Need.trivial,
        Need.some, true_and]))
  -- Keep x0 writes until a register is read. Rewriting the whole nested
  -- register function after a jump can exhaust kernel memory.
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Block.pre, execute, reg, put_apply,
      ↓reduceIte, State.pc, State.regs, State.mem, addZero, zeroAdd, BitVec.add_assoc]))

end BtcLean.Impl.ISA.RV64
