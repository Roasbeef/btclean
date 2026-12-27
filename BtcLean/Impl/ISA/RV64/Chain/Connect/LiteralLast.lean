import BtcLean.Impl.ISA.RV64.WideTactic

/-!
# Addresses in a large frame

`ConnectBlock` has a frame of more than 2048 bytes. The compiler loads a large offset into a
register and adds the stack pointer to it. Then the literal is the first operand of the sum, and the
rules of `rv_simp` do not combine it with the literal in the stack pointer. This module adds a rule
that puts the literal behind the other operand.

Checked claims:

* The rule is the commutativity of the addition, and the kernel checks each use of it.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open Lean Meta
open BtcLean.Impl.Btcd.RiscV (store64)
open BtcLean.Impl.ISA.Symbolic

/-- Put a literal behind the other operand of a sum. -/
simproc_decl literalLast ((_ + _ : BitVec 64)) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ a b := e | return .continue
  let number (x : Expr) : MetaM Bool := do
    let_expr BitVec.ofNat _ v := x | return false
    return (← getNatValue? v).isSome
  unless (← number a) && !(← number b) do return .continue
  let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let swapped ← mkAppOptM ``HAdd.hAdd #[word, word, word, none, b, a]
  return .visit { expr := swapped, proof? := some (← mkAppM ``BitVec.add_comm #[a, b]) }

/-- The rules of `rv_simp` with `literalLast`. -/
scoped macro_rules
  | `(tactic| rv_simp) => `(tactic|
    simp (config :=
      { decide := true, maxSteps := 1000000, implicitDefEqProofs := false }) only [
      Stretch.owes, Op.execute, Op.Allowed, RV64.Allowed, Wide.Allowed, Btcd.RiscV.execute,
      Wide.execute, resume, store64, ↓readPut, ↓readOperand, readKnown,
      sortPut, readMemory, ↓reduceIte, literalLast,
      BitVec.ofNat_eq_ofNat, addLiterals, subLiterals, subLiteral, BitVec.reduceNeg,
      BitVec.reduceNot, BitVec.reduceAnd,
      BitVec.reduceMul, Nat.reduceMul, Nat.reduceAdd, BitVec.reduceOr, BitVec.reduceXOr,
      BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft,
      BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceToNat, BitVec.reduceToInt,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.ushiftRight_zero,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.setWidth_eq, BitVec.signExtend_eq,
      BitVec.xor_self, BitVec.zero_and, BitVec.zero_or, BitVec.or_zero, BitVec.sub_zero,
      true_and, and_true, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_not, narrow_signed, narrow_wide, stored_byte])

end BtcLean.Impl.ISA.RV64.Wide
