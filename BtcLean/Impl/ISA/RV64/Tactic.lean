import BtcLean.Impl.ISA.RV64.Block
import Lean.Elab.Tactic

/-!
  # Automatic RV64 block execution

  The tactic computes a candidate block from the goal PC and the mapping
  hypothesis. The kernel rechecks the block by definitional equality in
  `finishes_block`. No result of the tactic evaluator appears as an axiom.
-/

namespace BtcLean.Impl.ISA.RV64

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV

private theorem put_zero (r : Nat → Word) (v : Word) : put r 0 v = r := rfl
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private def offsetOf (pc base : Expr) : MetaM Nat := do
  if ← isDefEq pc base then return 0
  let some delta := pc.getAppArgs.back? | throwError "expected a base-relative PC"
  unless ← isDefEq (← mkAppM ``HAdd.hAdd #[base, delta]) pc do
    throwError "expected an offset from {base}, got {pc}"
  let value ← whnf (← mkAppM ``BitVec.toNat #[delta])
  let some off ← getNatValue? value | throwError "unresolved PC offset {delta}"
  return off

/-- Execute up to the next control transfer, store or listed join offset.
The mapping supplies the linked image. The goal supplies the starting PC. -/
elab "rv_block " mapping:ident joins:num* : tactic => withMainContext do
  let mapped ← Term.elabTerm mapping none
  let ty := (← instantiateMVars (← inferType mapped)).consumeMData
  unless ty.isAppOfArity ``Text.Mapped 3 do
    throwError "expected a Text.Mapped hypothesis, got {ty}"
  let base := ty.getAppArgs[0]!
  let code := ty.getAppArgs[1]!
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``Finishes 2 do
    throwError "expected a finite return goal, got {target}"
  let st ← whnf target.getAppArgs[0]!
  unless st.isAppOfArity ``BtcLean.Impl.Btcd.RiscV.State.mk 3 do
    throwError "expected an explicit machine state"
  let pc := st.getAppArgs[0]!
  let off ← offsetOf pc base
  let cuts := joins.toList.map (·.getNat)
  let bytes ← unsafe evalExpr (Array (BitVec 8)) (← inferType code) code
  let fuel := bytes.size / 2 + 1
  let some block := decodeBlock bytes cuts off fuel
    | throwError "no complete block at offset {off}"
  -- Spell the decoded immediates as numerals so the caller's field lemmas match them.
  let term ← Meta.transform (toExpr block) (pre := fun e => do
    if e.isAppOfArity ``BitVec.ofNat 2 then
      if let some n ← getNatValue? e.appArg! then
        return .done (← mkNumeral (← inferType e) n)
    return .continue)
  let cert ← mkEqRefl (← mkAppM ``Option.some #[term])
  let rule ← mkAppM ``finishes_block #[mapped, toExpr cuts, toExpr off, toExpr fuel, term, cert]
  replaceMainGoal (← goal.apply rule)
  evalTactic (← `(tactic| decide))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Block.pre, execute, reg, put_apply, put_zero,
      ↓reduceIte, State.pc, State.regs, State.mem, addZero, zeroAdd, BitVec.add_assoc]))

end BtcLean.Impl.ISA.RV64
