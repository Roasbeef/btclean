import BtcLean.Impl.ISA.Reflect.Cell

/-!
  # Evaluation before use

  The kernel evaluates by need. A long run would therefore keep every
  intermediate computation inside the next one. The functions of this file
  take a description apart and pass on a copy that consists of numerals. They
  do not change the result.

  Checked claims:

  * passing on the copy gives the same result as passing on the original
-/

namespace BtcLean.Impl.ISA.Reflect

variable {α : Type}

/-- Evaluate a natural number. -/
def forceNat (n : Nat) (k : Nat → α) : α := match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Evaluation does not change the result. -/
theorem forceNat_eq (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- Evaluate a bitwise function. -/
def Bits.force : Bits → (Bits → α) → α
  | .leaf a, k => forceNat a fun a => k (.leaf a)
  | .node v l h, k => forceNat v fun v => l.force fun l => h.force fun h => k (.node v l h)

/-- Evaluation does not change the result. -/
theorem Bits.force_eq (b : Bits) (k : Bits → α) : b.force k = k b := by
  induction b generalizing k with
  | leaf a => rw [Bits.force, forceNat_eq]
  | node v l h low high => rw [Bits.force, forceNat_eq, low, high]

/-- Evaluate an expression. -/
def Expr.force : Expr → (Expr → α) → α
  | .sum n, k => forceNat n fun n => k (.sum n)
  | .bits b, k => b.force fun b => k (.bits b)

/-- Evaluation does not change the result. -/
theorem Expr.force_eq (e : Expr) (k : Expr → α) : e.force k = k e := by
  cases e
  · rw [Expr.force, forceNat_eq]
  · rw [Expr.force, Bits.force_eq]

/-- Evaluate a register value. -/
def Value.force : Value → (Value → α) → α
  | .top, k => k .top
  | .word .signed e, k => e.force fun e => k (.word .signed e)
  | .word .zero e, k => e.force fun e => k (.word .zero e)
  | .word .loose e, k => e.force fun e => k (.word .loose e)
  | .addr b off, k => forceNat b fun b => forceNat off fun off => k (.addr b off)

/-- Evaluation does not change the result. -/
theorem Value.force_eq (v : Value) (k : Value → α) : v.force k = k v := by
  unfold Value.force
  split <;> simp only [Expr.force_eq, forceNat_eq]

/-- Evaluate four bytes. -/
def Half.force : Half → (Half → α) → α
  | .none, k => k .none
  | .some e, k => e.force fun e => k (.some e)
  | .part m b, k => forceNat m fun m => b.force fun b => k (.part m b)

/-- Evaluation does not change the result. -/
theorem Half.force_eq (h : Half) (k : Half → α) : h.force k = k h := by
  cases h
  · rfl
  · rw [Half.force, Expr.force_eq]
  · rw [Half.force, forceNat_eq, Bits.force_eq]

/-- Evaluate eight bytes. -/
def Cell.force : Cell → (Cell → α) → α
  | .whole v, k => v.force fun v => k (.whole v)
  | .pair l h, k => l.force fun l => h.force fun h => k (.pair l h)

/-- Evaluation does not change the result. -/
theorem Cell.force_eq (c : Cell) (k : Cell → α) : c.force k = k c := by
  cases c
  · rw [Cell.force, Value.force_eq]
  · rw [Cell.force, Half.force_eq, Half.force_eq]

end BtcLean.Impl.ISA.Reflect
