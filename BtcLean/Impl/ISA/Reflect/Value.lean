import BtcLean.Impl.ISA.Reflect.Assignment
import BtcLean.Impl.ISA.Reflect.Mode
import Std.Tactic.BVDecide

/-!
  # Symbolic values of a 64-bit register

  A register holds a 32-bit word, an address or something unknown. An address
  is a base with a known offset. Offsets from base 0 are constants, and an
  operation on words accepts them as words.

  Checked claims:
  * The operations describe the result of the machine operation for every
    assignment that fits the operands.
-/

namespace BtcLean.Impl.ISA.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The contents of a 64-bit register or of 8 bytes of memory. -/
inductive Value where
  /-- Nothing is known. -/
  | top
  /-- A 32-bit word in the low half. -/
  | word (mode : Mode) (e : Expr)
  /-- An offset from a base address. -/
  | addr (base offset : Nat)
  deriving Repr, Inhabited, Lean.ToExpr

namespace Value

/-- The concrete contents fit the description. -/
def Holds (t : Table) (A : Assignment) (w : Word) : Value → Prop
  | top => True
  | word m e => m.Holds (A.den t e) w
  | addr b off => w = A.base b + BitVec.ofNat 64 off

/-- The word in the low half. -/
def expr : Value → Result Expr
  | word _ e => .ok e
  | addr b off => match b.beq 0 with
    | true => .ok (.const (off % 0x100000000))
    | false => .fail 3
  | top => .fail 4

/-- What the value says about the high half. -/
def mode : Value → Mode
  | word m _ => m
  | addr _ off => match Nat.blt off 0x80000000 with
    | true => .signed
    | false => match Nat.ble 0xffffffff80000000 off && Nat.blt off 0x10000000000000000 with
      | true => .signed
      | false => match Nat.blt off 0x100000000 with
        | true => .zero
        | false => .loose
  | top => .loose

variable {t : Table} {A : Assignment} {a b v : Value} {x y w : Word} {e : Expr}

/-- An offset from base 0 is a constant. -/
theorem constant_holds {b off : Nat} (zero : b.beq 0 = true)
    (h : (addr b off).Holds t A w) : w = BitVec.ofNat 64 off := by
  rw [Holds, Nat.eq_of_beq_eq_true zero, A.origin] at h
  rw [h]
  exact BitVec.zero_add _

private theorem const_den (off : Nat) :
    A.den t (.const (off % 0x100000000)) = BitVec.ofNat 32 off := by
  apply BitVec.eq_of_toNat_eq
  simp [Assignment.den, Expr.den, Expr.const, Bits.den]

/-- The mode and the word describe the whole register. -/
theorem expr_holds (h : v.expr = .ok e) (fits : v.Holds t A w) : v.mode.Holds (A.den t e) w := by
  unfold expr at h
  split at h
  · cases h
    exact fits
  · rename_i b off
    split at h
    · rename_i zero
      cases h
      obtain rfl := constant_holds zero fits
      rw [const_den]
      unfold mode
      dsimp only
      split
      · rename_i low
        have low := Nat.blt_eq.mp low
        have eq : BitVec.ofNat 32 off = (BitVec.ofNat 64 off).truncate 32 := by
          apply BitVec.eq_of_toNat_eq
          simp
        have small : (BitVec.ofNat 64 off).toNat < 0x80000000 := by
          rw [BitVec.toNat_ofNat]
          omega
        have small : BitVec.ofNat 64 off < 0x80000000#64 := small
        rw [eq]
        generalize BitVec.ofNat 64 off = z at small ⊢
        simp only [Mode.Holds]
        bv_decide
      · split
        · rename_i high
          rw [Bool.and_eq_true] at high
          have low := Nat.ble_eq.mp high.1
          have top := Nat.blt_eq.mp high.2
          have eq : BitVec.ofNat 32 off = (BitVec.ofNat 64 off).truncate 32 := by
            apply BitVec.eq_of_toNat_eq
            simp
          have large : 0xffffffff80000000 ≤ (BitVec.ofNat 64 off).toNat := by
            rw [BitVec.toNat_ofNat]
            omega
          have large : 0xffffffff80000000#64 ≤ BitVec.ofNat 64 off := large
          rw [eq]
          generalize BitVec.ofNat 64 off = z at large ⊢
          simp only [Mode.Holds]
          bv_decide
        · split
          · rename_i low
            have low := Nat.blt_eq.mp low
            apply BitVec.eq_of_toNat_eq
            simp
            omega
          · apply BitVec.eq_of_toNat_eq
            simp
    · contradiction
  · contradiction

/-- The word is the low half of the register. -/
theorem expr_low (h : v.expr = .ok e) (fits : v.Holds t A w) : w.truncate 32 = A.den t e :=
  (expr_holds h fits).low

/-- The second description follows from the first. -/
def fits : Value → Value → Bool
  | _, top => true
  | word m x, word n y => (n.beq .loose || m.beq n) && x.beq y
  | addr p i, addr q j => p.beq q && i.beq j
  | _, _ => false

/-- A weaker description fits the same contents. -/
theorem fits_holds (h : fits a b = true) (ha : a.Holds t A w) : b.Holds t A w := by
  unfold fits at h
  split at h
  · trivial
  · rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rw [Holds, ← Expr.eq_of_beq h.2]
    rcases h.1 with eq | eq
    · rw [Mode.eq_of_beq eq]
      exact Mode.Holds.low ha
    · rw [← Mode.eq_of_beq eq]
      exact ha
  · rw [Bool.and_eq_true] at h
    rwa [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
  · contradiction

/-- Both registers hold the same address. -/
def same : Value → Value → Bool
  | addr p i, addr q j => p.beq q && i.beq j
  | _, _ => false

/-- Addresses that compare equal are equal. -/
theorem eq_of_same (h : same a b = true) : a = b := by
  unfold same at h
  split at h
  · rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  · contradiction

/-- Registers with the same address are equal. -/
theorem same_eq (h : same a b = true) (ha : a.Holds t A x) (hb : b.Holds t A y) : x = y := by
  unfold same at h
  split at h
  · rw [Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2] at hb
    exact ha.trans hb.symm
  · contradiction

/-- Add two words. The mode is the one of the instruction. -/
def add (t : Table) (m : Mode) (a b : Value) : Result Value :=
  a.expr.bind fun x => b.expr.bind fun y => (t.add x y).bind fun e => .ok (word m e)

/-- The description of a sum of words. -/
theorem add_holds {m : Mode} (ready : t.Ready) (h : add t m a b = .ok v) (ha : a.Holds t A x)
    (hb : b.Holds t A y) (sum : m.Holds (x.truncate 32 + y.truncate 32) w) : v.Holds t A w := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  rw [expr_low hp ha, expr_low hq hb] at sum
  rwa [Holds, Assignment.den, Table.add_den ready he]

/-- Subtract two words. -/
def sub (t : Table) (m : Mode) (a b : Value) : Result Value :=
  a.expr.bind fun x => b.expr.bind fun y => (t.sub x y).bind fun e => .ok (word m e)

/-- The description of a difference of words. -/
theorem sub_holds {m : Mode} (ready : t.Ready) (h : sub t m a b = .ok v) (ha : a.Holds t A x)
    (hb : b.Holds t A y) (sum : m.Holds (x.truncate 32 - y.truncate 32) w) : v.Holds t A w := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  rw [expr_low hp ha, expr_low hq hb] at sum
  rwa [Holds, Assignment.den, Table.sub_den ready he]

/-- Rotate the low half to the right and keep the bits of a mask. -/
def turn (t : Table) (m : Mode) (n mask : Nat) (a : Value) : Result Value :=
  a.expr.bind fun x => (t.turn n mask x).bind fun e => .ok (word m e)

/-- The description of a rotated and masked word. -/
theorem turn_holds {m : Mode} {n mask : Nat} (h : turn t m n mask a = .ok v) (ha : a.Holds t A x)
    (eq : n < 32 → m.Holds (BitVec.ofNat 32 mask &&& (x.truncate 32).rotateRight n) w) :
    v.Holds t A w := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  obtain ⟨lt, den⟩ := Table.turn_den (free := A.free) he
  have := eq lt
  rw [expr_low hp ha] at this
  rwa [Holds, Assignment.den, den]

/-- Add two registers of 64 bits. An address plus a constant is an address. -/
def plus (t : Table) (a b : Value) : Result Value :=
  match a, b with
  | addr p i, addr q j => match q.beq 0 with
    | true => .ok (addr p ((i + j) % 0x10000000000000000))
    | false => match p.beq 0 with
      | true => .ok (addr q ((i + j) % 0x10000000000000000))
      | false => .fail 5
  | x, addr q j => match q.beq 0 && j.beq 0 with
    | true => .ok x
    | false => add t .loose x (addr q j)
  | addr p i, y => match p.beq 0 && i.beq 0 with
    | true => .ok y
    | false => add t .loose (addr p i) y
  | x, y => add t .loose x y

private theorem loose_sum : Mode.loose.Holds (x.truncate 32 + y.truncate 32) (x + y) := by
  simp only [Mode.Holds]
  bv_decide

private theorem offset_sum (i j : Nat) : BitVec.ofNat 64 ((i + j) % 0x10000000000000000) =
    BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The description of a sum of 64 bits. -/
theorem plus_holds (ready : t.Ready) (h : plus t a b = .ok v) (ha : a.Holds t A x)
    (hb : b.Holds t A y) : v.Holds t A (x + y) := by
  unfold plus at h
  split at h
  · split at h
    · rename_i zero
      cases h
      have hb := constant_holds zero hb
      rw [Holds] at ha ⊢
      rw [ha, hb, offset_sum, BitVec.add_assoc]
    · split at h
      · rename_i zero
        cases h
        have ha := constant_holds zero ha
        rw [Holds] at hb ⊢
        rw [ha, hb, offset_sum]
        ac_rfl
      · contradiction
  · split at h
    · rename_i zero
      cases h
      rw [Bool.and_eq_true] at zero
      rw [constant_holds zero.1 hb, Nat.eq_of_beq_eq_true zero.2]
      simpa using ha
    · exact add_holds ready h ha hb loose_sum
  · split at h
    · rename_i zero
      cases h
      rw [Bool.and_eq_true] at zero
      rw [constant_holds zero.1 ha, Nat.eq_of_beq_eq_true zero.2]
      simpa using hb
    · exact add_holds ready h ha hb loose_sum
  · exact add_holds ready h ha hb loose_sum

/-- Combine two registers with a bitwise operation. -/
def bitwise (t : Table) (f : Nat → Nat → Nat) (a b : Value) : Result Value :=
  a.expr.bind fun x => b.expr.bind fun y => (t.bitwise f x y).bind fun e =>
    .ok (word (a.mode.meet b.mode) e)

/-- The description of a bitwise operation on 64 bits. It has to agree with
the operation on words for the low half and for both ways to fill the high
half. -/
theorem bitwise_holds {f : Nat → Nat → Nat} {g : BitVec 32 → BitVec 32 → BitVec 32}
    {g' : Word → Word → Word} (op : Bitwise f g)
    (low : ∀ x y, (g' x y).truncate 32 = g (x.truncate 32) (y.truncate 32))
    (signed : ∀ x y, g' (x.signExtend 64) (y.signExtend 64) = (g x y).signExtend 64)
    (zero : ∀ x y, g' (x.setWidth 64) (y.setWidth 64) = (g x y).setWidth 64)
    (h : bitwise t f a b = .ok v) (ha : a.Holds t A x) (hb : b.Holds t A y) :
    v.Holds t A (g' x y) := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  have hx := expr_holds hp ha
  have hy := expr_holds hq hb
  have loose : (g' x y).truncate 32 = g (A.den t p) (A.den t q) := by
    rw [low, hx.low, hy.low]
  rw [Holds, Assignment.den, Table.bitwise_den op he]
  change (a.mode.meet b.mode).Holds (g (A.den t p) (A.den t q)) (g' x y)
  cases ma : a.mode <;> cases mb : b.mode <;> rw [ma] at hx <;> rw [mb] at hy <;>
    first
    | exact loose
    | (rw [Mode.Holds] at hx hy; rw [hx, hy]; first | exact signed _ _ | exact zero _ _)

/-- The conjunction of two registers. -/
theorem and_holds (h : bitwise t Nat.land a b = .ok v) (ha : a.Holds t A x)
    (hb : b.Holds t A y) : v.Holds t A (x &&& y) :=
  bitwise_holds .and (fun x y => by bv_decide) (fun x y => by bv_decide)
    (fun x y => by bv_decide) h ha hb

/-- The disjunction of two registers. -/
theorem or_holds (h : bitwise t Nat.lor a b = .ok v) (ha : a.Holds t A x)
    (hb : b.Holds t A y) : v.Holds t A (x ||| y) :=
  bitwise_holds .or (fun x y => by bv_decide) (fun x y => by bv_decide)
    (fun x y => by bv_decide) h ha hb

/-- The exclusive disjunction of two registers. -/
theorem xor_holds (h : bitwise t Nat.xor a b = .ok v) (ha : a.Holds t A x)
    (hb : b.Holds t A y) : v.Holds t A (x ^^^ y) :=
  bitwise_holds .xor (fun x y => by bv_decide) (fun x y => by bv_decide)
    (fun x y => by bv_decide) h ha hb

end Value

end BtcLean.Impl.ISA.Reflect
