import BtcLean.Impl.Btcd.RiscV.Text
import Lean.Elab.Tactic

/-!
  # Computing candidate blocks

  Each ISA supplies the decoder, state constructor and soundness theorem.
  The tactic quotes the computed block and offers reflexivity as its
  certificate. A faulty evaluator or quotation cannot justify a different
  instruction sequence to the kernel.
-/

namespace BtcLean.Impl.ISA

open Lean Meta Elab Tactic

/-- Read a concrete byte offset from a PC relative to the mapped symbol. -/
def blockOffset (pc base : Expr) : MetaM Nat := do
  -- Comparing a large concrete offset with zero can unfold thousands
  -- of successors. Recognize the explicit addition before reduction.
  let explicit := pc.isAppOfArity ``HAdd.hAdd 6 &&
    pc.getAppArgs[4]!.consumeMData == base.consumeMData
  unless explicit do
    if ← isDefEq pc base then return 0
  let some delta := pc.getAppArgs.back? | throwError "expected a base-relative PC"
  unless ← isDefEq (← mkAppM ``HAdd.hAdd #[base, delta]) pc do
    throwError "expected an offset from {base}, got {pc}"
  let value ← whnf (← mkAppM ``BitVec.toNat #[delta])
  let some off ← getNatValue? value | throwError "unresolved PC offset {delta}"
  return off

/-- Quote block immediates as signed numerals so the caller's field
lemmas match the registers and offsets in the computed continuation. -/
def quoteBlock {α : Type} [ToExpr α] (block : α) : MetaM Expr :=
  Meta.transform (toExpr block) (pre := fun e => do
    if e.isAppOfArity ``BitVec.ofNat 2 then
      if let some n ← getNatValue? e.appArg! then
        if let some bits ← getNatValue? e.appFn!.appArg! then
          if 2 * n ≥ 2 ^ bits then
            let mag ← mkNumeral (← inferType e) (2 ^ bits - n)
            return .done (← mkAppM ``Neg.neg #[mag])
        return .done (← mkNumeral (← inferType e) n)
    return .continue)

/-- Find the goal's symbol offset, compute a block and apply its ISA-specific
soundness theorem with a kernel-checked decode equality. -/
def applyBlock {α : Type} [ToExpr α] (mapping : TSyntax `ident) (cuts : List Nat)
    (targetName stateName ruleName : Name)
    (decode : Array (BitVec 8) → List Nat → Nat → Nat → Option α) : TacticM Unit := do
  let mapped ← Term.elabTerm mapping none
  let ty := (← instantiateMVars (← inferType mapped)).consumeMData
  unless ty.isAppOfArity ``BtcLean.Impl.Btcd.RiscV.Text.Mapped 3 do
    throwError "expected a Text.Mapped hypothesis, got {ty}"
  let base := ty.getAppArgs[0]!
  let code := ty.getAppArgs[1]!
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOf targetName && target.getAppNumArgs ≥ 2 do
    throwError "expected a {targetName} goal, got {target}"
  -- Checked rules can carry a permission map before the state and postcondition.
  let st ← whnf target.getAppArgs[target.getAppNumArgs - 2]!
  unless st.isAppOf stateName do
    throwError "expected an explicit machine state"
  let pc := st.getAppArgs[0]!
  let off ← blockOffset pc base
  let bytes ← unsafe evalExpr (Array (BitVec 8)) (← inferType code) code
  let fuel := bytes.size
  let some block := decode bytes cuts off fuel
    | throwError "no complete block at offset {off}"
  let term ← quoteBlock block
  let cert ← mkEqRefl (← mkAppM ``Option.some #[term])
  let rule ← mkAppM ruleName #[mapped, toExpr cuts, toExpr off, toExpr fuel, term, cert]
  replaceMainGoal (← goal.apply rule)

end BtcLean.Impl.ISA
