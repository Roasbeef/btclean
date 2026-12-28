import BtcLean.Impl.ISA.Tape.Extend
import BtcLean.Impl.ISA.Tape.Trace
import Lean.Elab.Tactic

/-!
  # Equations between the words of a run

  Checked claims:
  * The operations on words are the operations that `bv_decide` knows.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

variable (x y : Word)

theorem apply_less : Binary.less.apply x y = bif x.ult y then 1#64 else 0#64 := by
  change bit (Nat.blt x.toNat y.toNat) = _
  rw [show Nat.blt x.toNat y.toNat = x.ult y by
    rw [Bool.eq_iff_iff, Nat.blt_eq, BitVec.ult, decide_eq_true_iff]]
  cases x.ult y <;> rfl

theorem apply_lessSigned : Binary.lessSigned.apply x y = bif x.slt y then 1#64 else 0#64 := by
  change bit (x.slt y) = _
  cases x.slt y <;> rfl

theorem apply_equal : Binary.equal.apply x y = bif x == y then 1#64 else 0#64 := by
  change bit (x == y) = _
  cases x == y <;> rfl

private theorem shift_eq : (y &&& 63#64).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem apply_left : Binary.left.apply x y = x <<< (y &&& 63#64) := by
  rw [BitVec.shiftLeft_eq', shift_eq]
  rfl

theorem apply_right : Binary.right.apply x y = x >>> (y &&& 63#64) := by
  rw [BitVec.ushiftRight_eq', shift_eq]
  rfl

theorem apply_rightSigned : Binary.rightSigned.apply x y = x.sshiftRight' (y &&& 63#64) := by
  rw [BitVec.sshiftRight', shift_eq]
  rfl

theorem apply_add : Binary.add.apply x y = x + y := rfl
theorem apply_sub : Binary.sub.apply x y = x - y := rfl
theorem apply_mul : Binary.mul.apply x y = x * y := rfl
theorem apply_and : Binary.and.apply x y = x &&& y := rfl
theorem apply_or : Binary.or.apply x y = x ||| y := rfl
theorem apply_xor : Binary.xor.apply x y = x ^^^ y := rfl

/-- A choice between two words. -/
theorem of_choose (F : Calls) (f : Nat → Word) (c a b : Operand) :
    (Operation.choose c a b).of F f = bif c.of f == 0#64 then b.of f else a.of f := by
  change (match c.of f == 0 with | true => b.of f | false => a.of f) =
    bif c.of f == 0 then _ else _
  cases c.of f == 0 <;> rfl

open Lean Meta Elab Tactic

/-- The elements of a closed list. -/
private partial def elements (l : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match l.getAppFnArgs with
  | (``List.cons, #[_, x, rest]) => elements rest (acc.push x)
  | _ => acc

/-- The numbers of the words that an operation uses. -/
private def used (op : Expr) : Array Nat :=
  let rec go (e : Expr) (acc : Array Nat) : Array Nat := match e with
    | .app (.const ``Operand.node _) i => match i.nat? <|> i.rawNatLit? with
      | some n => acc.push n
      | none => acc
    | .app f a => go a (go f acc)
    | _ => acc
  go op #[]

/-- The operations of a function, and those that follow them. -/
private partial def operations (e : Expr) : MetaM (Array Expr) := do
  match e.getAppFnArgs with
  | (``Extract.extend, #[e, more]) =>
    return (← (elements more).mapM whnfD) ++ (← operations e)
  | (``Extract.first, #[e, _]) => operations e
  | (name, _) => return elements ((← getConstInfo name).value!.getAppArgs[0]!)

/-- `tape_cone h [cuts] [targets]` adds the equations of the words between the numbers `cuts` and
the numbers `targets`, for a trace `h`. The arguments of the function are cuts as well. -/
elab "tape_cone " h:term:max " [" cuts:num,* "]" " [" targets:num,* "]" : tactic =>
    withMainContext do
  let trace ← elabTerm h none
  let type ← whnfR (← inferType trace)
  let (``Trace, #[_, e, last, _, _]) := type.getAppFnArgs
    | throwError "a trace is needed"
  let ops ← operations e
  let some last := last.nat? | throwError "the last number must be a numeral"
  let first := last + 1 - ops.size
  let mut done : Std.HashSet Nat := .ofArray (cuts.getElems.map (·.getNat))
  let mut todo := targets.getElems.map (·.getNat)
  let mut nodes : Array Nat := #[]
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    unless i < first || done.contains i do
      done := done.insert i
      nodes := nodes.push i
      todo := todo ++ used ops[last - i]!
  for i in nodes do
    let op := ops[last - i]!
    let found ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``some #[op]))
      (← mkEq (← mkAppM ``operationAt #[mkApp (mkConst ``Extract.ops) e, mkNatLit last,
        mkNatLit i]) (← mkAppM ``some #[op]))
    let le ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit i, mkNatLit last])
    let fact ← mkAppM ``Trace.step #[trace, found, le]
    liftMetaTactic fun goal => do
      let (_, goal) ← goal.note (.mkSimple s!"n{i}") fact
      return [goal]
  let names := nodes.map fun i => mkIdent (.mkSimple s!"n{i}")
  evalTactic (← `(tactic| simp only [↓of_choose, Operation.of, Operand.of, apply_less,
    apply_lessSigned, apply_equal, apply_left, apply_right, apply_rightSigned, apply_add,
    apply_sub, apply_mul, apply_and, apply_or, apply_xor] at $[$names:ident]*))

end BtcLean.Impl.ISA.Tape
