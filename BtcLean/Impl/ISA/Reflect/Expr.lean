import BtcLean.Impl.ISA.Reflect.Table

/-!
  # Words as sums or as bitwise functions

  An expression is in one of the two normal forms. An operation converts its
  operands to the form that it needs. The table names the operand when it
  has the other form. It also names a bitwise function of more than three
  words, because the message schedule of SHA-1 mixes words without sums.

  Checked claims:
  * Both conversions keep the value.
  * Addition, subtraction, bitwise operations and shifts of expressions
    compute the operation on their values.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- A 32-bit word in terms of named words. -/
inductive Expr where
  /-- A packed sum. -/
  | sum (n : Nat)
  /-- A bitwise function. -/
  | bits (b : Bits)
  deriving Repr, Inhabited, Lean.ToExpr

namespace Expr

/-- The value of an expression. -/
def den (ρ : Nat → BitVec 32) : Expr → BitVec 32
  | sum n => sumValue ρ n
  | bits b => b.den ρ

/-- A constant. -/
def const (c : Nat) : Expr := bits (.leaf c)

/-- Compare two expressions in the same form. -/
def beq : Expr → Expr → Bool
  | sum n, sum m => n.beq m
  | bits b, bits c => b.beq c
  | _, _ => false

/-- Expressions that compare equal are equal. -/
theorem eq_of_beq {a b : Expr} (h : beq a b = true) : a = b := by
  unfold beq at h
  split at h
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Bits.eq_of_beq h]
  · contradiction

end Expr

namespace Table

variable {t : Table} {free : Nat → BitVec 32}

/-- A numeral below 2^64 is a constant. -/
private theorem sum_const {n : Nat} (small : n < 0x10000000000000000) :
    sumValue (t.value free) n = BitVec.ofNat 32 n := by
  rw [sumValue, show capacity = 1023 + 1 from rfl, laneSum_small small, value_zero]
  exact BitVec.mul_one _

/-- The packed sum of an expression. -/
def toSum (t : Table) : Expr → Result Nat
  | .sum n => .ok n
  | .bits (.leaf c) => .ok (c % 0x100000000)
  | .bits (.node v l h) => match (Bits.node v l h).word with
    | some k => match t.look k with
      | .sum n => .ok n
      | _ => unit k
    | none => (t.intern (.bits (.node v l h))).bind unit

/-- The packed sum has the value of the expression. -/
theorem toSum_den {e : Expr} {n : Nat} (h : t.toSum e = .ok n) :
    sumValue (t.value free) n = e.den (t.value free) := by
  unfold toSum at h
  split at h
  · cases h
    rfl
  · cases h
    rw [sum_const (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), Expr.den, Bits.den]
    apply BitVec.eq_of_toNat_eq
    simp
  · split at h
    · rename_i k word
      rw [Expr.den, Bits.den_word word]
      split at h
      · rename_i n' def'
        cases h
        rw [value_look (by rw [def']; exact fun h => nomatch h) 0, def']
        rfl
      · exact value_unit h
    · obtain ⟨k, name, one⟩ := Result.of_bind h
      rw [value_unit one, value_intern name 0]
      rfl

/-- The bitwise function of an expression. The search tree also knows the sums that consist
of one name. A function with many tests stays behind its name. -/
def toBits (t : Table) : Expr → Result Bits
  | .bits b => match b.deep 3 with
    | true => (t.intern (.bits b)).bind fun k => .ok (.var (32 * k))
    | false => .ok b
  | .sum n => match Nat.blt n 0x10000000000000000 with
    | true => .ok (.leaf n)
    | false =>
      let k := t.names.find (Definition.sum n).key
      match n.beq (1 <<< (64 * k)) && Nat.blt k capacity with
      | true => match t.look k with
        | .bits b => match b.deep 3 with
          | true => .ok (.var (32 * k))
          | false => .ok b
        | _ => .ok (.var (32 * k))
      | false => (t.intern (.sum n)).bind fun k => .ok (.var (32 * k))

private theorem den_name (ρ : Nat → BitVec 32) (k : Nat) : (Bits.var (32 * k)).den ρ = ρ k := by
  rw [Bits.den_var, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
  exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]

/-- The bitwise function has the value of the expression. -/
theorem toBits_den {e : Expr} {b : Bits} (h : t.toBits e = .ok b) :
    b.den (t.value free) = e.den (t.value free) := by
  unfold toBits at h
  split at h
  · split at h
    · obtain ⟨k, name, eq⟩ := Result.of_bind h
      cases eq
      rw [den_name, value_intern name 0]
      rfl
    · cases h
      rfl
  · rename_i n
    dsimp only at h
    rw [Expr.den]
    split at h
    · rename_i small
      cases h
      rw [sum_const (Nat.blt_eq.mp small), Bits.den]
    · split at h
      · rename_i one
        rw [Bool.and_eq_true] at one
        have sum : sumValue (t.value free) n =
            t.value free (t.names.find (Definition.sum n).key) := by
          conv_lhs => rw [Nat.eq_of_beq_eq_true one.1]
          rw [sumValue, laneSum_unit (Nat.blt_eq.mp one.2), Nat.zero_add]
        rw [sum]
        split at h
        · rename_i b' def'
          split at h
          · cases h
            exact den_name _ _
          · cases h
            rw [value_look (by rw [def']; exact fun h => nomatch h) 0, def']
            rfl
        · cases h
          exact den_name _ _
      · obtain ⟨k, name, eq⟩ := Result.of_bind h
        cases eq
        rw [den_name, value_intern name 0]
        rfl

/-- Add two expressions. -/
def add (t : Table) (a b : Expr) : Result Expr :=
  (t.toSum a).bind fun x => (t.toSum b).bind fun y =>
    .ok (.sum ((x &&& t.mask) + (y &&& t.mask) &&& t.mask))

/-- The sum has the sum of the values. -/
theorem add_den (ready : t.Ready) {a b e : Expr} (h : t.add a b = .ok e) :
    e.den (t.value free) = a.den (t.value free) + b.den (t.value free) := by
  obtain ⟨x, hx, h⟩ := Result.of_bind h
  obtain ⟨y, hy, h⟩ := Result.of_bind h
  cases h
  rw [Expr.den, ready, sumValue, laneSum_mask, laneSum_add, ← toSum_den hx, ← toSum_den hy]
  rfl

/-- Subtract an expression. -/
def sub (t : Table) (a b : Expr) : Result Expr :=
  (t.toSum a).bind fun x => (t.toSum b).bind fun y =>
    .ok (.sum ((x &&& t.mask) + ((y &&& t.mask) * 0xffffffff &&& t.mask) &&& t.mask))

/-- The difference has the difference of the values. -/
theorem sub_den (ready : t.Ready) {a b e : Expr} (h : t.sub a b = .ok e) :
    e.den (t.value free) = a.den (t.value free) - b.den (t.value free) := by
  obtain ⟨x, hx, h⟩ := Result.of_bind h
  obtain ⟨y, hy, h⟩ := Result.of_bind h
  cases h
  rw [Expr.den, ready, sumValue, laneSum_mask, laneSum_add, laneSum_scale _ _ _ _ (by decide),
    ← toSum_den hx, ← toSum_den hy]
  change _ + (-1#32) * _ = _
  rw [BitVec.neg_mul, BitVec.one_mul, BitVec.sub_eq_add_neg]
  rfl

/-- Combine two expressions with a bitwise operation. -/
def bitwise (t : Table) (f : Nat → Nat → Nat) (a b : Expr) : Result Expr :=
  (t.toBits a).bind fun x => (t.toBits b).bind fun y => .ok (.bits (x.apply f y))

/-- The combination has the operation on the values. -/
theorem bitwise_den {f : Nat → Nat → Nat} {g : BitVec 32 → BitVec 32 → BitVec 32}
    (op : Bitwise f g) {a b e : Expr} (h : t.bitwise f a b = .ok e) :
    e.den (t.value free) = g (a.den (t.value free)) (b.den (t.value free)) := by
  obtain ⟨x, hx, h⟩ := Result.of_bind h
  obtain ⟨y, hy, h⟩ := Result.of_bind h
  cases h
  rw [Expr.den, Bits.den_apply op, toBits_den hx, toBits_den hy]

/-- Rotate an expression to the right and keep the bits of a mask. -/
def turn (t : Table) (n mask : Nat) (a : Expr) : Result Expr :=
  match Nat.blt n 32 with
  | true => (t.toBits a).bind fun x => .ok (.bits ((x.rotate n).map (Nat.land mask)))
  | false => .fail 2

/-- The result has the rotated and masked value. -/
theorem turn_den {n mask : Nat} {a e : Expr} (h : t.turn n mask a = .ok e) : n < 32 ∧
    e.den (t.value free) = BitVec.ofNat 32 mask &&& (a.den (t.value free)).rotateRight n := by
  unfold turn at h
  split at h
  · rename_i lt
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    cases h
    have lt := Nat.blt_eq.mp lt
    exact ⟨lt, by rw [Expr.den, Bits.den_map .and, Bits.den_rotate lt, toBits_den hx]⟩
  · contradiction

end Table

end BtcLean.Impl.ISA.Reflect
