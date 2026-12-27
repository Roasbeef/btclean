import BtcLean.Impl.ISA.Reflect.Value

/-!
  # Known numbers and words of an x86-64 register

  An instruction reads the low 8, 32 or 64 bits of a register. A result of 32
  bits clears the high half.

  Checked claims:
  * A known number is the value of the low bits.
  * The operations describe the results of the machine for every state that
    fits the operands.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect

/-- The number in the low `n` bits, if it is known. -/
def number (n : Nat) : Value → Option Nat
  | .addr 0 x => some (x % 0x10000000000000000)
  | .word m (.bits (.leaf c)) => match n with
    | 32 => some (c % 0x100000000)
    | 64 => match m with
      | .zero => some (c % 0x100000000)
      | _ => none
    | _ => none
  | _ => none

/-- The word in the low half with a cleared high half. -/
def cut : Value → Value
  | .addr 0 x => .addr 0 (x % 0x100000000)
  | .word _ e => .word .zero e
  | _ => .top

/-- A bitwise operation on 32 bits. -/
def bits32 (t : Table) (f : Nat → Nat → Nat) (a b : Value) : Result Value :=
  a.expr.bind fun x => b.expr.bind fun y => (t.bitwise f x y).bind fun e => .ok (.word .zero e)

/-- The difference of 64 bits. -/
def minus : Value → Value → Result Value
  | .addr p i, .addr q j => match p.beq q with
    | true => .ok (.addr 0 ((i + (0x10000000000000000 - j % 0x10000000000000000)) %
        0x10000000000000000))
    | false => match q.beq 0 with
      | true => .ok (.addr p ((i + (0x10000000000000000 - j % 0x10000000000000000)) %
          0x10000000000000000))
      | false => .fail 20
  | _, _ => .fail 20

/-- The product with a small power of two, for an address. -/
def scaled (t : Table) (k : Nat) (v : Value) : Result Value := match k with
  | 0 => .ok v
  | k => match number 64 v with
    | some x => .ok (.addr 0 (x <<< k % 0x10000000000000000))
    | none => match Nat.blt k 32 with
      | true => Value.turn t .loose ((32 - k) % 32) (Bits.ones <<< k % 0x100000000) v
      | false => .fail 21

variable {t : Table} {A : Assignment} {a b v : Value} {x y w : Word} {n k i : Nat}

/-- An offset from base 0 describes a number. -/
theorem known (h : w = BitVec.ofNat 64 i) : (Value.addr 0 i).Holds t A w := by
  rw [Value.Holds, A.origin, h]
  exact (BitVec.zero_add _).symm

/-- A known number is the value of the low bits. -/
theorem number_holds (h : number n v = some i) (fits : v.Holds t A w) (small : n ≤ 64) :
    w.setWidth n = BitVec.ofNat n i := by
  unfold number at h
  split at h
  · cases h
    rw [Value.constant_holds rfl fits]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · rename_i m c
    have low := Mode.Holds.low fits
    have den : A.den t (.bits (.leaf c)) = BitVec.ofNat 32 c := by
      simp [Assignment.den, Expr.den, Bits.den]
    rw [den] at low
    split at h
    · cases h
      refine low.trans ?_
      apply BitVec.eq_of_toNat_eq
      simp
    · split at h
      · cases h
        rw [Value.Holds, den, Mode.Holds] at fits
        rw [fits]
        apply BitVec.eq_of_toNat_eq
        simp
      · contradiction
    · contradiction
  · contradiction

/-- A known number of 64 bits is the whole register. -/
theorem number_whole (h : number 64 v = some i) (fits : v.Holds t A w) :
    w = BitVec.ofNat 64 i := by
  simpa using number_holds h fits (Nat.le_refl _)

/-- A constant is a number. -/
theorem constant (n : Nat) (x : BitVec n) :
    (Value.addr 0 x.toNat).Holds t A (x.setWidth 64) := by
  refine known (BitVec.eq_of_toNat_eq ?_)
  simp

/-- An immediate operand is a number. -/
theorem literal (x : Word) : (Value.addr 0 x.toNat).Holds t A x := by
  simpa using constant (t := t) (A := A) 64 x

/-- A result of 32 bits. -/
theorem cut_holds (fits : v.Holds t A w) : (cut v).Holds t A ((w.setWidth 32).setWidth 64) := by
  unfold cut
  split
  · rw [Value.constant_holds rfl fits]
    refine known (BitVec.eq_of_toNat_eq ?_)
    simp
  · rw [Value.Holds, ← Mode.Holds.low fits]
    rfl
  · trivial

/-- The description of a bitwise operation on 32 bits. -/
theorem bits32_holds {f : Nat → Nat → Nat} {g : BitVec 32 → BitVec 32 → BitVec 32}
    (op : Bitwise f g) (h : bits32 t f a b = .ok v) (ha : a.Holds t A x) (hb : b.Holds t A y) :
    v.Holds t A ((g (x.setWidth 32) (y.setWidth 32)).setWidth 64) := by
  obtain ⟨p, hp, h⟩ := Result.of_bind h
  obtain ⟨q, hq, h⟩ := Result.of_bind h
  obtain ⟨e, he, h⟩ := Result.of_bind h
  cases h
  have hx : x.setWidth 32 = _ := Value.expr_low hp ha
  have hy : y.setWidth 32 = _ := Value.expr_low hq hb
  rw [Value.Holds, Assignment.den, Table.bitwise_den op he, hx, hy]
  rfl

private theorem difference (i j : Nat) :
    BitVec.ofNat 64 ((i + (0x10000000000000000 - j % 0x10000000000000000)) %
      0x10000000000000000) = BitVec.ofNat 64 i - BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The description of a difference of 64 bits. -/
theorem minus_holds (h : minus a b = .ok v) (ha : a.Holds t A x) (hb : b.Holds t A y) :
    v.Holds t A (x - y) := by
  unfold minus at h
  split at h
  · rename_i p i q j
    rw [Value.Holds] at ha
    split at h
    · rename_i same
      cases h
      rw [Value.Holds] at hb
      rw [Nat.eq_of_beq_eq_true same] at ha
      rw [ha, hb, Value.Holds, difference, A.origin]
      generalize A.base q = z
      generalize BitVec.ofNat 64 i = i
      generalize BitVec.ofNat 64 j = j
      bv_decide
    · split at h
      · rename_i zero
        cases h
        rw [ha, Value.constant_holds zero hb, Value.Holds, difference, BitVec.sub_eq_add_neg,
          BitVec.sub_eq_add_neg, BitVec.add_assoc]
      · contradiction
  · contradiction

private theorem shifted_low (y : Word) (n : Nat) :
    Mode.loose.Holds (y.truncate 32 <<< n) (y <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp [lt]

/-- A shift to the left is a rotation with a mask. -/
theorem left_mask {n : Nat} (y : BitVec 32) (lt : n < 32) :
    BitVec.ofNat 32 (Bits.ones <<< n % 0x100000000) &&& y.rotateRight ((32 - n) % 32) =
      y <<< n := by
  interval_cases n <;> simp only [Bits.ones] <;> bv_decide

/-- A shift to the right is a rotation with a mask. -/
theorem right_mask {n : Nat} (y : BitVec 32) (lt : n < 32) :
    BitVec.ofNat 32 (Bits.ones >>> n) &&& y.rotateRight n = y >>> n := by
  interval_cases n <;> simp only [Bits.ones] <;> bv_decide

/-- The description of a scaled index. -/
theorem scaled_holds (h : scaled t k a = .ok v) (ha : a.Holds t A x) :
    v.Holds t A (x <<< k) := by
  unfold scaled at h
  split at h
  · cases h
    simpa using ha
  · split at h
    · rename_i i eq
      cases h
      rw [number_whole eq ha]
      refine known (BitVec.eq_of_toNat_eq ?_)
      simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]
    · split at h
      · refine Value.turn_holds h ha fun _ => ?_
        rw [left_mask _ (Nat.blt_eq.mp ‹_›)]
        exact shifted_low _ _
      · contradiction

end BtcLean.Impl.ISA.X86.Reflect
