import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # Automatic execution on the wide RV64 machine

  `rv_run` reads the stretch at the current address out of a loaded image. The
  kernel decodes the stretch again. The region facts in the context settle the
  memory permissions and the values of the loads. What remains is the state
  behind the stretch.

  The registers are a chain of writes on top of an older register file. The
  chain has one entry for each register, in ascending order from the outside.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Symbolic

private def falsity : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- The value of register `j` in a chain of writes, with a proof if the chain
has writes. -/
partial def registerValue (r : Expr) (j : Nat) : MetaM (Expr × Option Expr) := do
  let r := r.consumeMData
  let same := (mkApp r (mkNatLit j)).headBeta
  match_expr r with
  | put older i v =>
    let some k ← getNatValue? i | return (same, none)
    if k = j ∧ k ≠ 0 then
      return (v, some (mkAppN (mkConst ``put_hit) #[mkNatLit j, older, v, falsity]))
    let skip := mkAppN (mkConst ``put_skip) #[i, mkNatLit j, older, v, falsity]
    let (w, proof?) ← registerValue older j
    match proof? with
    | some proof => return (w, some (← mkEqTrans skip proof))
    | none => return (w, some skip)
  | _ => return (same, none)

/-- Read a register from a chain of writes. -/
simproc_decl readPut (put _ _ _ _) := fun e => do
  let_expr put r i v j := e | return .continue
  let some k ← getNatValue? j | return .continue
  let (w, some proof) ← registerValue (mkApp3 (mkConst ``put) r i v) k | return .continue
  return .visit { expr := w, proof? := some proof }

/-- Read an operand register. Register zero is zero. -/
simproc_decl readOperand (reg _ _) := fun e => do
  let_expr reg r j := e | return .continue
  let some k ← getNatValue? j | return .continue
  if k = 0 then return .done { expr := mkWord 0, proof? := some (mkApp (mkConst ``reg_zero) r) }
  let w := (mkApp r (mkNatLit k)).headBeta
  return .visit { expr := w, proof? := some (mkApp3 (mkConst ``reg_other) (mkNatLit k) r falsity) }

/-- Insert a write into an ordered chain. -/
partial def insertWrite (r : Expr) (j : Nat) (b : Expr) : MetaM (Expr × Option Expr) := do
  let whole := mkApp3 (mkConst ``put) r (mkNatLit j) b
  if j = 0 then return (r, some (mkApp2 (mkConst ``put_none) r b))
  match_expr r with
  | put older i a =>
    let some k ← getNatValue? i | return (whole, none)
    if k = j then
      return (mkApp3 (mkConst ``put) older (mkNatLit j) b,
        some (mkApp4 (mkConst ``put_same) older i a b))
    if j < k then return (whole, none)
    let (inner, proof?) ← insertWrite older j b
    let swap := mkAppN (mkConst ``put_swap) #[i, mkNatLit j, older, a, b, falsity]
    let out := mkApp3 (mkConst ``put) inner i a
    match proof? with
    | none => return (out, some swap)
    | some proof =>
      let lift ← mkCongrArg (← withLocalDeclD `q (← inferType older) fun q =>
        mkLambdaFVars #[q] (mkApp3 (mkConst ``put) q i a)) proof
      return (out, some (← mkEqTrans swap lift))
  | _ => return (whole, none)

/-- Keep the chain of register writes in order. -/
simproc_decl sortPut (put _ _ _) := fun e => do
  let_expr put r i v := e | return .continue
  let some k ← getNatValue? i | return .continue
  let (out, some proof) ← insertWrite r k v | return .continue
  return .done { expr := out, proof? := some proof }

/-- Simplify the obligations of a stretch and the state behind it. -/
macro "rv_simp" : tactic => `(tactic|
  simp (config :=
    { decide := true, maxSteps := 1000000, implicitDefEqProofs := false }) only [
    Stretch.owes, Op.execute, Op.Allowed, RV64.Allowed, Wide.Allowed, Btcd.RiscV.execute,
    Wide.execute, resume, store64, ↓readPut, ↓readOperand, sortPut, readMemory, ↓reduceIte,
    BitVec.ofNat_eq_ofNat, addLiterals, subLiterals, BitVec.reduceNeg, BitVec.reduceNot,
    BitVec.reduceAnd,
    BitVec.reduceMul, BitVec.reduceOr, BitVec.reduceXOr,
    BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft,
    BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceToNat, BitVec.reduceToInt,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.ushiftRight_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.setWidth_eq, BitVec.signExtend_eq,
    BitVec.xor_self, BitVec.zero_and, BitVec.zero_or, BitVec.or_zero, BitVec.sub_zero,
    true_and, and_true, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
    ite_not, narrow_signed, narrow_wide])

/-- Is the hypothesis a fact that survives changes of writable memory? It
returns the rule for the transport. -/
def transport? (type mem : Expr) : Option Name :=
  match_expr type with
  | Loaded _ _ m => if m == mem then some ``Loaded.frozen else none
  | Linked _ _ _ m => if m == mem then some ``Linked.frozen else none
  | _ => none

/-- Settle the permissions in front of the rest of the run and move the facts
about the code to the new memory. -/
partial def settle (goal : MVarId) (mem : Expr) : TacticM (List MVarId) := goal.withContext do
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  match_expr type with
  | And a b =>
    let left ← mkFreshExprSyntheticOpaqueMVar a
    let right ← mkFreshExprSyntheticOpaqueMVar b
    goal.assign (mkApp4 (mkConst ``And.intro) a b left right)
    let rest ← settle right.mvarId! mem
    let first ← settle left.mvarId! mem
    return rest ++ first
  | _ =>
    if let some proof ← proveRegion type then
      goal.assign proof
      return []
    if type.isForall && type.bindingDomain!.isAppOf ``Frozen then
      let heap := type.bindingDomain!.appArg!
      let (keep, goal) ← goal.intro1
      let mut goal := goal
      if heap != mem then
        for decl in ← goal.withContext getLCtx do
          if decl.isImplementationDetail then continue
          let fact ← goal.withContext <| instantiateMVars decl.type
          if let some rule := transport? fact mem then
            let proof ← goal.withContext <| mkAppM rule #[decl.toExpr, mkFVar keep]
            let next ← goal.assert decl.userName (mkApp fact.appFn! heap) proof
            goal := (← next.intro1P).2
            goal ← goal.tryClear decl.fvarId
      goal ← goal.tryClear keep
      return [goal]
    return [goal]

/-- Execute from the current address up to the next branch, call or return, or
up to one of the listed offsets of the function. The hypothesis says that the
function is loaded. -/
elab "rv_run " code:ident joins:num* : tactic => withMainContext do
  let cuts := joins.toList.map (·.getNat)
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr Leads p lib state post := target | throwError "expected a run, got {target}"
  let state ← whnfR state
  let_expr BtcLean.Impl.Btcd.RiscV.State.mk pc r m := state
    | throwError "expected an explicit machine state"
  let some at_ ← wordLit? pc | throwError "the address {pc} is not a literal"
  let code ← elabTerm code none
  let type ← whnfR (← instantiateMVars (← inferType code))
  let_expr Loaded _ i _ := type | throwError "expected a loaded function, got {type}"
  let image ← whnfD i
  let_expr CodeImage.mk base bytes := image | throwError "unknown image {image}"
  let some start ← wordLit? base | throwError "unknown start {base}"
  let code8 ← unsafe evalExpr (Array (BitVec 8)) (← inferType bytes) bytes
  unless start ≤ at_ && at_ < start + code8.size do
    throwError "the address {at_} is not in this function"
  let off := at_ - start
  let some block := stretch code8 cuts off code8.size
    | throwError "no complete stretch at offset {off}"
  let rec length : Stretch → Nat
    | .next _ _ tail => length tail + 1
    | .last .. => 1
  let term := toExpr block
  let next := mkApp3 (mkConst ``BtcLean.Impl.Btcd.RiscV.State.mk) (mkWord at_) r m
  let rest ← withLocalDeclD `s (mkConst ``BtcLean.Impl.Btcd.RiscV.State) fun s => do
    let heap := mkApp (mkConst ``BtcLean.Impl.Btcd.RiscV.State.mem) s
    mkLambdaFVars #[s] (← mkArrow (mkApp3 (mkConst ``Frozen) p m heap)
      (mkApp4 (mkConst ``Leads) p lib s post))
  let owes := mkApp4 (mkConst ``Stretch.owes) p rest next term
  let ok ← mkFreshExprSyntheticOpaqueMVar owes
  let blockType := mkConst ``Stretch
  let truth := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
  goal.assign (mkAppN (mkConst ``leads_loaded) #[p, lib, post, m, i, mkWord at_, r, code,
    toExpr cuts, mkNatLit off, mkNatLit (length block), term,
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) blockType)
      (mkApp2 (mkConst ``Option.some [0]) blockType term),
    truth, mkApp2 (mkConst ``Eq.refl [1]) word (mkWord at_), ok])
  replaceMainGoal [ok.mvarId!]
  evalTactic (← `(tactic| rv_simp))
  let goal ← getMainGoal
  replaceMainGoal (← settle goal m)

/-- Write the current value of a register into the chain. -/
elab "rv_show" ids:(ppSpace num)+ : tactic => do
  for id in ids do
    let j := id.raw.toNat
    let goal ← getMainGoal
    let next ← goal.withContext do
      let target := (← instantiateMVars (← goal.getType)).consumeMData
      let_expr Leads p lib state post := target | throwError "expected a run, got {target}"
      let state ← whnfR state
      let_expr BtcLean.Impl.Btcd.RiscV.State.mk pc r m := state
        | throwError "expected an explicit machine state"
      let (v, proof?) ← registerValue r j
      let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let value := proof?.getD (mkApp2 (mkConst ``Eq.refl [1]) word v)
      let own := mkAppN (mkConst ``put_own) #[r, mkNatLit j, v, value]
      let (out, proof?) ← insertWrite r j v
      let back ← mkEqSymm own
      let proof ← match proof? with
        | some proof => mkEqTrans back proof
        | none => pure back
      let state := mkApp3 (mkConst ``BtcLean.Impl.Btcd.RiscV.State.mk) pc out m
      let ok ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Leads) p lib state post)
      goal.assign (mkAppN (mkConst ``leads_regs) #[p, lib, post, m, pc, out, r, proof, ok])
      return ok.mvarId!
    replaceMainGoal [next]

/-- The register file `r` with the listed values, in ascending order. -/
syntax "regs!" term:max "[" (num " ↦ " term),* "]" : term

macro_rules
  | `(regs! $r [$[$i ↦ $v],*]) => do
    let mut out := r
    for (i, v) in (i.zip v).reverse do
      out ← `(put $out $i $v)
    return out

/-- Close a return. What remains is the claim about the result. -/
macro "rv_return" : tactic => `(tactic|
  (refine leads_return (by assumption) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩ (by region) ?_
   try simp only [↓readPut]))

end BtcLean.Impl.ISA.RV64.Wide
