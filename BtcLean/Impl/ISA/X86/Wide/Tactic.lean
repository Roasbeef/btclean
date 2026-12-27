import BtcLean.Impl.ISA.Symbolic.Solve
import BtcLean.Impl.ISA.X86.Wide.Repeat

/-!
  # Automatic execution on the wide x86-64 machine

  `x_run` reads the stretch at the current address out of a loaded image. The
  kernel decodes the stretch again. The region facts in the context settle the
  memory permissions and the values of the loads. What remains is the state
  behind the stretch.

  The registers are a chain of writes on top of an older register file. The
  chain has one entry for each register, in ascending order from the outside.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps keeps_nil keeps_cons)
open BtcLean.Impl.ISA.Symbolic

private def falsity : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)

mutual

/-- The value of register `j` in a chain of writes, with a proof if it is not
the read itself. At the end of the chain the hypotheses can give the value:
an equation for the register or a list of registers that a call kept. -/
partial def registerValue (r : Expr) (j : Nat) : MetaM (Expr × Option Expr) := do
  let r := r.consumeMData
  match_expr r with
  | put older i v =>
    let same := mkApp r (mkNatLit j)
    let some k ← getNatValue? i | return (same, none)
    if k = j then
      return (v, some (mkApp3 (mkConst ``put_hit) older (mkNatLit j) v))
    let skip := mkAppN (mkConst ``put_skip) #[i, mkNatLit j, older, v, falsity]
    let (w, proof?) ← registerValue older j
    match proof? with
    | some proof => return (w, some (← mkEqTrans skip proof))
    | none => return (w, some skip)
  | _ => if r.isFVar then knownValue r j else return ((mkApp r (mkNatLit j)).headBeta, none)

/-- The value of a register that a hypothesis gives. -/
partial def knownValue (r : Expr) (j : Nat) : MetaM (Expr × Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    match_expr (← instantiateMVars decl.type).consumeMData with
    | Eq _ a v =>
      unless a.isApp && a.appFn! == r do continue
      let some k ← getNatValue? a.appArg! | continue
      unless k = j do continue
      if v.isApp && v.appFn!.isFVar && v.appFn! != r then
        if let some i ← getNatValue? v.appArg! then
          if let (w, some proof) ← registerValue v.appFn! i then
            return (w, some (← mkEqTrans decl.toExpr proof))
      return (v, some decl.toExpr)
    | Keeps l u older =>
      unless u == r do continue
      let items ← kept l
      unless items.contains j do continue
      let truth := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let first := mkAppN (mkConst ``RV64.Wide.Keeps.at)
        #[older, u, mkNatLit j, l, decl.toExpr, truth]
      let (v, proof?) ← registerValue older j
      match proof? with
      | some proof => return (v, some (← mkEqTrans first proof))
      | none => return (v, some first)
    | _ => pure ()
  return (mkApp r (mkNatLit j), none)

/-- The entries of a literal list of registers. -/
partial def kept (l : Expr) : MetaM (List Nat) := do
  let l := (← instantiateMVars l).consumeMData
  match_expr l with
  | List.nil _ => return []
  | List.cons _ a t =>
    let some k ← getNatValue? a | throwError "{a} is not a literal"
    return k :: (← kept t)
  | _ =>
    let some next ← delta? l | throwError "{l} is not a literal list"
    kept next

end

/-- Read a register from a chain of writes. -/
simproc_decl readPut (put _ _ _ _) := fun e => do
  let_expr put r i v j := e | return .continue
  let some k ← getNatValue? j | return .continue
  let (w, some proof) ← registerValue (mkApp3 (mkConst ``put) r i v) k | return .continue
  return .visit { expr := w, proof? := some proof }

/-- Read a register of an unknown file if a hypothesis gives the value. -/
simproc_decl readKnown (_) := fun e => do
  unless e.isApp && e.appFn!.isFVar do return .continue
  let some k ← getNatValue? e.appArg! | return .continue
  let (w, some proof) ← registerValue e.appFn! k | return .continue
  return .visit { expr := w, proof? := some proof }

private theorem number_at {m heap : Memory} {x o a b : Word} {n k v : Nat}
    (same : Same (a, n) m heap) (first : At x o a) (second : At x o b) (size : k = n)
    (value : number m b k = v) : number heap a n = v := by
  rw [same.number, ← value, size, show a = x + o from first, show b = x + o from second]

/-- Read a number that a hypothesis gives for an older memory. The two
addresses can differ in the form of a literal distance. -/
simproc_decl readNumber (number _ _ _) := fun e => do
  let_expr number heap a n := e | return .continue
  let facts ← gather
  let r ← regionAt a n
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let_expr Eq _ x v := (← instantiateMVars decl.type).consumeMData | continue
    let_expr number older b k := x | continue
    let there ← splitAddress b
    let near := r.start.lit.isSome && r.start.lit == there.lit
    unless ← withReducible <| isDefEq k n <&&>
        ((pure near <&&> isDefEq r.start.base there.base) <||> isDefEq b a) do continue
    let some same ← proveSame facts r older heap | continue
    let (first, second) ← if near then pure (r.start.proof, there.proof) else
      let refl := mkApp (mkConst ``At.base) a
      pure (refl, refl)
    let proof ← mkAppM ``number_at #[same, first, second, ← mkEqRefl k, decl.toExpr]
    return .visit { expr := v, proof? := some proof }
  return .continue

/-- Prove that the listed registers have the same values in two files. -/
elab (name := xKeepsTactic) "x_keeps" : tactic => withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr Keeps l q r := type | throwError "expected a list of kept registers"
  let nat := mkConst ``Nat
  let mut proof := mkApp2 (mkConst ``keeps_nil) r q
  let mut rest := mkApp (mkConst ``List.nil [0]) nat
  for j in (← kept l).reverse do
    let (v, one?) ← registerValue q j
    let (w, two?) ← registerValue r j
    unless ← isDefEq v w do throwError "register {j} has the value {v} instead of {w}"
    let one := one?.getD (← mkEqRefl v)
    let h ← match two? with
      | some two => mkEqTrans one (← mkEqSymm two)
      | none => pure one
    proof := mkAppN (mkConst ``keeps_cons) #[r, q, mkNatLit j, rest, h, proof]
    rest := mkApp3 (mkConst ``List.cons [0]) nat (mkNatLit j) rest
  goal.assign proof
  replaceMainGoal []

/-- Insert a write into an ordered chain. -/
partial def insertWrite (r : Expr) (j : Nat) (b : Expr) : MetaM (Expr × Option Expr) := do
  let whole := mkApp3 (mkConst ``put) r (mkNatLit j) b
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

/-- Write the subtraction of a literal from a symbolic number as an addition. -/
simproc_decl subCounter (BitVec.ofNat 64 _ - _) := fun e => do
  let_expr HSub.hSub _ _ _ _ x b := e | return .continue
  let_expr BitVec.ofNat _ a := x | return .continue
  let_expr BitVec.ofNat _ b := b | return .continue
  let (none, some k) := (← getNatValue? a, ← getNatValue? b) | return .continue
  let c := (2 ^ 64 - k % 2 ^ 64) % 2 ^ 64
  let truth := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return .visit { expr := ← mkAppM ``HAdd.hAdd #[x, mkWord c]
                  proof? := some (mkAppN (mkConst ``sub_literal)
                    #[x, mkNatLit k, mkNatLit c, truth]) }

/-- Write an address in front of a distance. The address starts with a variable
or with a register of a variable state. -/
simproc_decl distanceLast (BitVec.ofNat 64 _ + _) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ x b := e | return .continue
  let start := if b.isAppOfArity ``HAdd.hAdd 6 then b.appFn!.appArg! else b
  unless start.getAppFn.isFVar do return .continue
  return .visit { expr := ← mkAppM ``HAdd.hAdd #[b, x]
                  proof? := some (mkApp3 (mkConst ``BitVec.add_comm) (mkNatLit 64) x b) }

/-- Simplify the obligations of a stretch and the state behind it. -/
macro (name := xSimpTactic) "x_simp" : tactic => `(tactic|
  simp (config :=
    { decide := true, maxSteps := 1000000, implicitDefEqProofs := false }) only [
    Stretch.owes, Allowed, Reaches, Modifies, Vector, Pushes,
    wide_effect, turn, double, putHalves, low,
    after_some, after_none, after_map, after_if, after_unless, after_filled, after_copied,
    canonical_if, canonical_literal,
    read_64, read_32, read_16, read_8,
    putReg_64, putReg_32, putReg_16, putReg_8,
    blend_read_8, blend_read_16, blend_twice_8, blend_zero_8, narrow_8, narrow_16, narrow_wide,
    widen_8, widen_16, narrow_8_32, widen_8_32, load_wide,
    load_part, load_part_16, load_part_32, load_first, load_first_16, load_first_32,
    lanes_clear, lanes_equal, lanes_xor, scan_64, scan_32, wide_toNat, shifted, bit,
    minus_tests, bits_tests, plus_tests, borrow_tests, tested_tests, carry_tests, bit_tests,
    counted_tests, quotients_32, quotients_64, quotients_unsigned, below_test,
    Bool.toNat_false, Bool.toNat_true,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    ↓readPut, readKnown, sortPut, readMemory, ↓reduceIte,
    BitVec.ofNat_eq_ofNat, addLiterals, subLiterals, subLiteral, subCounter, distanceLast,
    BitVec.reduceNeg,
    BitVec.reduceNot, BitVec.reduceAnd, BitVec.reduceMul, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceSub, Nat.reduceMod, BitVec.reduceOr, BitVec.reduceXOr,
    BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceSignExtend,
    BitVec.reduceSetWidth, BitVec.reduceToNat, BitVec.reduceToInt,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_shiftLeft,
    BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.setWidth_eq, BitVec.signExtend_eq,
    BitVec.xor_self, BitVec.zero_and, BitVec.zero_or, BitVec.or_zero, BitVec.sub_zero,
    BitVec.and_self, BitVec.or_self, BitVec.sub_self,
    true_and, and_true, ite_self, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, Bool.not_eq_true', decide_eq_false_iff_not, decide_not,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
    ite_not, not_lt, not_le])

/-- Is the hypothesis a fact that survives changes of writable memory? Such a
predicate has the memory as its last argument and a theorem `frozen`. -/
def transport? (type mem : Expr) : MetaM (Option Name) := do
  let some head := type.getAppFn.constName? | return none
  unless type.isApp && type.appArg! == mem do return none
  let rule := head ++ `frozen
  return if (← getEnv).contains rule then some rule else none

/-- Move the facts about the memory `mem` to the memory `heap`. The variable
`keep` says that only writable bytes changed. -/
def transport (goal : MVarId) (keep : FVarId) (mem heap : Expr) : MetaM MVarId := do
  let mut goal := goal
  if heap != mem then
    for decl in ← goal.withContext getLCtx do
      if decl.isImplementationDetail then continue
      let fact ← goal.withContext <| instantiateMVars decl.type
      if let some rule ← goal.withContext <| transport? fact mem then
        let proof ← goal.withContext <| mkAppM rule #[decl.toExpr, mkFVar keep]
        let next ← goal.assert decl.userName (mkApp fact.appFn! heap) proof
        goal := (← next.intro1P).2
        goal ← goal.tryClear decl.fvarId
  goal.tryClear keep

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
  | Or a b =>
    if ← withReducible goal.assumptionCore then return []
    let right ← mkFreshExprSyntheticOpaqueMVar b
    unless ← withReducible right.mvarId!.assumptionCore do return [goal]
    goal.assign (mkApp3 (mkConst ``Or.inr) a b right)
    return []
  | _ =>
    if let some proof ← proveRegion type then
      goal.assign proof
      return []
    if ← withReducible goal.assumptionCore then return []
    if type.isForall && type.bindingDomain!.isAppOf ``Frozen then
      let heap := type.bindingDomain!.appArg!
      let (keep, goal) ← goal.intro1
      let goal ← transport goal keep mem heap
      return [goal]
    return [goal]

/-- Execute from the current address up to the next branch, call or return, or
up to one of the listed offsets of the function. The hypothesis says that the
function is loaded. -/
elab "x_run " code:ident joins:num* : tactic => withMainContext do
  let cuts := joins.toList.map (·.getNat)
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr Leads p lib state claim := target | throwError "expected a run, got {target}"
  let (name, goal) ← (← goal.define `claim (← inferType claim) claim).intro1P
  replaceMainGoal [goal]
  goal.withContext do
  let post := mkFVar name
  let goal ← goal.replaceTargetDefEq (mkApp4 (mkConst ``Leads) p lib state post)
  let state ← whnfR state
  let_expr BtcLean.Impl.ISA.X86.State.mk pc r f m fs := state
    | throwError "expected an explicit machine state"
  let some at_ ← wordLit? pc | throwError "the address {pc} is not a literal"
  let code ← elabTerm code none
  let type ← whnfR (← instantiateMVars (← inferType code))
  let_expr Loaded _ i loaded := type | throwError "expected a loaded function, got {type}"
  unless ← withReducible <| isDefEq loaded m do
    throwError "the function is loaded in another memory: {loaded}"
  let image ← whnfD i
  let_expr CodeImage.mk base bytes := image | throwError "unknown image {image}"
  let some start ← wordLit? base | throwError "unknown start {base}"
  let code8 ← unsafe evalExpr (Array (BitVec 8)) (← inferType bytes) bytes
  unless start ≤ at_ && at_ < start + code8.size do
    throwError "the address {at_} is not in this function"
  let off := at_ - start
  let code8 := code8.toList
  let some block := stretch code8 cuts code8.length off (code8.drop off)
    | throwError "no complete stretch at offset {off}"
  let rec length : Stretch → Nat
    | .next _ _ tail => length tail + 1
    | .last .. => 1
  let term := toExpr block
  let next := mkAppN (mkConst ``BtcLean.Impl.ISA.X86.State.mk) #[mkWord at_, r, f, m, fs]
  let rest ← withLocalDeclD `s (mkConst ``BtcLean.Impl.ISA.X86.State) fun s => do
    let heap := mkApp (mkConst ``BtcLean.Impl.ISA.X86.State.mem) s
    mkLambdaFVars #[s] (← mkArrow (mkApp3 (mkConst ``Frozen) (mkApp (mkConst ``user) p) m heap)
      (mkApp4 (mkConst ``Leads) p lib s post))
  let owes := mkApp4 (mkConst ``Stretch.owes) p rest term next
  let ok ← mkFreshExprSyntheticOpaqueMVar owes
  let blockType := mkConst ``Stretch
  let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
  goal.assign (mkAppN (mkConst ``leads_loaded) #[p, lib, post, m, i, mkWord at_, r, f, fs, code,
    toExpr cuts, mkNatLit off, mkNatLit (length block), term,
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) blockType)
      (mkApp2 (mkConst ``Option.some [0]) blockType term),
    mkApp2 (mkConst ``Eq.refl [1]) word (mkWord at_), ok])
  replaceMainGoal [ok.mvarId!]
  evalTactic (← `(tactic| x_simp))
  let goals ← settle (← getMainGoal) m
  replaceMainGoal <| ← goals.mapM fun goal => goal.withContext do
    let type := (← instantiateMVars (← goal.getType)).replaceFVar post claim
    (← goal.replaceTargetDefEq type).tryClear name

/-- Write the current value of a register into the chain. -/
elab "x_show" ids:(ppSpace num)+ : tactic => do
  for id in ids do
    let j := id.raw.toNat
    let goal ← getMainGoal
    let next ← goal.withContext do
      let target := (← instantiateMVars (← goal.getType)).consumeMData
      let_expr Leads p lib state post := target | throwError "expected a run, got {target}"
      let state ← whnfR state
      let_expr BtcLean.Impl.ISA.X86.State.mk pc r f m fs := state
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
      let state := mkAppN (mkConst ``BtcLean.Impl.ISA.X86.State.mk) #[pc, out, f, m, fs]
      let ok ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Leads) p lib state post)
      goal.assign (mkAppN (mkConst ``leads_regs) #[p, lib, post, m, pc, out, r, fs, f, proof, ok])
      return ok.mvarId!
    replaceMainGoal [next]

/-- The register file `r` with the listed values, in ascending order. -/
syntax "gprs!" term:max "[" (num " ↦ " term),* "]" : term

macro_rules
  | `(gprs! $r [$[$i ↦ $v],*]) => do
    let mut out := r
    for (i, v) in (i.zip v).reverse do
      out ← `(put $out $i $v)
    return out

/-- Settle a condition of a function theorem at a call. -/
macro (name := xSideTactic) "x_side" : tactic => `(tactic|
  (try simp only [↓readPut, readKnown, readMemory, Forward, narrow_wide]) <;> first
    | with_reducible assumption
    | region
    | decide
    | with_reducible rfl
    | (simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]; done)
    | (simp only [subLiteral, readNumber]; with_reducible assumption)
    | skip)

/-- Close a return. What remains is the claim about the result. -/
macro (name := xReturnTactic) "x_return" : tactic => `(tactic|
  (refine leads_back (by first | with_reducible rfl | x_side)
    (by simp only [↓readPut, readKnown, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero])
    (by x_keeps) (by x_side) (by first | with_reducible assumption | region) ?_
   try simp only [↓readPut, readKnown]))

/-- Settle a fact about the registers or the memory at the head of a loop. -/
macro (name := xFactTactic) "x_fact" : tactic => `(tactic| first
  | with_reducible assumption
  | x_keeps
  | region
  | (simp only [↓readPut, readKnown, Forward]; with_reducible assumption)
  | simp only [↓readPut, readKnown, readMemory, subLiteral, addLiterals, BitVec.add_assoc,
      BitVec.add_zero, Nat.mul_zero, Nat.reduceMul, step_up]
  | skip)

/-- Call a function with the given theorem. The names are those of the new
registers, the new memory, the changes and the result. Conditions of the
theorem that are not settled come first. -/
syntax "x_call " term " with " ident ident ident rcasesPat : tactic

/-- Move the facts about the old memory of a call to the new one. -/
elab "x_transport " keep:ident : tactic => withMainContext do
  let keep ← getFVarId keep
  let type := (← instantiateMVars (← keep.getType)).consumeMData
  let_expr Frozen _ m heap := type | throwError "expected a call, got {type}"
  replaceMainGoal [← transport (← getMainGoal) keep m heap]

macro_rules
  | `(tactic| x_call $spec with $q $heap $changes $out) => `(tactic|
    (refine leads_after (by apply $spec <;> x_side) (by assumption) ?_
     intro $q flags $heap top kept forward $changes out frozen
     try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero]
       at top $changes:ident out
     try simp only [readNumber] at out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     revert out
     rintro $out:rcasesPat))

/-- Jump to a function with the given theorem instead of a call. The names are
those of the last registers, the last memory and the result. -/
syntax "x_tail " term " with " ident ident rcasesPat : tactic

macro_rules
  | `(tactic| x_tail $spec with $q $heap $out) => `(tactic|
    (refine leads_tail (by apply $spec <;> x_side) (by x_side) (by x_fact) (by x_keeps)
       (fun _ changes => ?_) ?_
     · try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero]
         at changes
       region
     intro $q $heap changes out
     try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero] at out
     revert out
     rintro $out:rcasesPat))

/-- Forget how a repeated store cleared a range. The names are those of the
new memory, the changes and the zeros. -/
macro "x_clear " heap:ident changes:ident zeros:ident : tactic => `(tactic|
  (refine leads_cleared (by decide) ?_
   intro $heap $changes $zeros frozen
   try simp only [Nat.reduceMul] at $changes:ident $zeros:ident
   x_transport frozen))

/-- Forget how a repeated copy filled a range. The names are those of the new
memory, the changes and the copy. -/
macro "x_copied " heap:ident changes:ident copy:ident : tactic => `(tactic|
  (refine leads_copied (by decide) ?_
   intro $heap $changes $copy frozen
   try simp only [Nat.reduceMul] at $changes:ident $copy:ident
   x_transport frozen))

end BtcLean.Impl.ISA.X86.Wide
