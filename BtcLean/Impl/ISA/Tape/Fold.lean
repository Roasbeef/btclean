import BtcLean.Impl.ISA.Reflect.Force
import BtcLean.Impl.ISA.Tape.Binary
import BtcLean.Impl.ISA.Tape.Operand

/-!
  # Operations that need no entry in the log

  Checked claims:
  * The result of a computation with constants is the result of the operation.
  * Sums with zero and similar operations return one of the operands.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- The number one or zero. -/
def bitNat (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

/-- Compute with constants. -/
def compute (op : Binary) (x y : Nat) : Option Nat :=
  forceNat (x % 0x10000000000000000) fun x => forceNat (y % 0x10000000000000000) fun y =>
  match op with
  | .add => some ((x + y) % 0x10000000000000000)
  | .sub => some ((x + (0x10000000000000000 - y)) % 0x10000000000000000)
  | .mul => some (x * y % 0x10000000000000000)
  | .high => some (x * y / 0x10000000000000000)
  | .and => some (Nat.land x y)
  | .or => some (Nat.lor x y)
  | .xor => some (Nat.xor x y)
  | .left => some (x <<< (y % 64) % 0x10000000000000000)
  | .right => some (x >>> (y % 64))
  | .less => some (bitNat (Nat.blt x y))
  | .equal => some (bitNat (x.beq y))
  | .rightSigned => match Nat.blt x 0x8000000000000000 with
    | true => some (x >>> (y % 64))
    | false => some (0x10000000000000000 - 1 - (0x10000000000000000 - 1 - x) >>> (y % 64))
  | .lessSigned => match Nat.blt x 0x8000000000000000 && Nat.blt y 0x8000000000000000 with
    | true => some (bitNat (Nat.blt x y))
    | false => none
  | .highSigned => none

/-- The result, if it is a constant or one of the operands. -/
def fold (op : Binary) : Operand → Operand → Option Operand
  | .const x, .const y => match compute op x y with
    | some z => some (.const z)
    | none => none
  | .node i, .const y => match y.beq 0 with
    | true => match op with
      | .add | .sub | .or | .xor | .left | .right | .rightSigned => some (.node i)
      | .and | .mul | .high => some (.const 0)
      | _ => none
    | false => none
  | .const x, .node i => match x.beq 0 with
    | true => match op with
      | .add | .or | .xor => some (.node i)
      | .and | .mul | .high => some (.const 0)
      | _ => none
    | false => none
  | .node _, .node _ => none

variable {op : Binary} {x y z : Nat} {words : List Word} {a b c : Operand} {v w : Word}

private theorem ofNat_mod (x : Nat) :
    BitVec.ofNat 64 (x % 0x10000000000000000) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem ofNat_bit (c : Bool) : BitVec.ofNat 64 (bitNat c) = bit c := by
  cases c <;> rfl

/-- The result of a computation with constants. -/
theorem compute_eq (h : compute op x y = some z) :
    BitVec.ofNat 64 z = op.apply (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) := by
  unfold compute at h
  rw [forceNat_eq, forceNat_eq] at h
  have lx : x % 0x10000000000000000 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have ly : y % 0x10000000000000000 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have ex := ofNat_mod x
  have ey := ofNat_mod y
  rw [← ex, ← ey]
  generalize x % 0x10000000000000000 = x at h lx
  generalize y % 0x10000000000000000 = y at h ly
  have nx : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx]
  have ny : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ly]
  cases op with
  | add =>
    cases h
    rw [ofNat_mod, BitVec.ofNat_add]
    rfl
  | sub =>
    cases h
    apply BitVec.eq_of_toNat_eq
    change _ = (BitVec.ofNat 64 x - BitVec.ofNat 64 y).toNat
    rw [BitVec.toNat_sub, nx, ny, ofNat_mod, BitVec.toNat_ofNat]
    omega
  | mul =>
    cases h
    rw [ofNat_mod, BitVec.ofNat_mul]
    rfl
  | high =>
    cases h
    change _ = BitVec.ofNat 64 (_ / 0x10000000000000000)
    rw [nx, ny]
  | highSigned => cases h
  | and =>
    cases h
    apply BitVec.eq_of_toNat_eq
    change _ = (BitVec.ofNat 64 x &&& BitVec.ofNat 64 y).toNat
    rw [BitVec.toNat_and, nx, ny, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ ly)
  | or =>
    cases h
    apply BitVec.eq_of_toNat_eq
    change _ = (BitVec.ofNat 64 x ||| BitVec.ofNat 64 y).toNat
    rw [BitVec.toNat_or, nx, ny, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow lx ly)
  | xor =>
    cases h
    apply BitVec.eq_of_toNat_eq
    change _ = (BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 y).toNat
    rw [BitVec.toNat_xor, nx, ny, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow lx ly)
  | left =>
    cases h
    apply BitVec.eq_of_toNat_eq
    change _ = (BitVec.ofNat 64 x <<< ((BitVec.ofNat 64 y).toNat % 64)).toNat
    rw [BitVec.toNat_shiftLeft, nx, ny, ofNat_mod, BitVec.toNat_ofNat]
  | right =>
    cases h
    apply BitVec.eq_of_toNat_eq
    change _ = (BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 y).toNat % 64)).toNat
    rw [BitVec.toNat_ushiftRight, nx, ny, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((Nat.shiftRight_le _ _).trans_lt lx)
  | rightSigned =>
    dsimp only at h
    change _ = (BitVec.ofNat 64 x).sshiftRight ((BitVec.ofNat 64 y).toNat % 64)
    rw [ny]
    split at h
    · rename_i pos
      have pos := Nat.blt_eq.mp pos
      cases h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sshiftRight_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr
        (by rw [nx]; omega)), nx, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt ((Nat.shiftRight_le _ _).trans_lt lx)
    · rename_i neg
      have neg := mt Nat.blt_eq.mpr (Bool.eq_false_iff.mp neg)
      cases h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sshiftRight_of_msb_true (BitVec.msb_eq_true_iff_two_mul_ge.mpr
        (by rw [nx]; omega)), nx, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (by decide))
  | less =>
    cases h
    rw [ofNat_bit]
    change _ = bit (Nat.blt _ _)
    rw [nx, ny]
  | lessSigned =>
    dsimp only at h
    split at h
    · rename_i pos
      rw [Bool.and_eq_true] at pos
      have p1 := Nat.blt_eq.mp pos.1
      have p2 := Nat.blt_eq.mp pos.2
      cases h
      rw [ofNat_bit]
      refine congrArg bit ?_
      rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff,
        BitVec.toInt_eq_toNat_of_lt (by rw [nx]; omega),
        BitVec.toInt_eq_toNat_of_lt (by rw [ny]; omega), nx, ny]
      omega
    · contradiction
  | equal =>
    cases h
    rw [ofNat_bit]
    refine congrArg bit ?_
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, ← BitVec.toNat_inj, nx, ny]

/-- The constant or operand is the result. -/
theorem fold_value (h : fold op a b = some c) (ha : a.value words = some v)
    (hb : b.value words = some w) : c.value words = some (op.apply v w) := by
  unfold fold at h
  split at h
  · split at h
    · rename_i x y z eq
      cases h
      cases ha
      cases hb
      exact congrArg some (compute_eq eq)
    · contradiction
  · split at h
    · rename_i i y zero
      obtain rfl := Nat.eq_of_beq_eq_true zero
      cases hb
      cases op <;> cases h <;> first
        | (rw [ha]; exact congrArg some (by simp [Binary.apply]))
        | exact congrArg some (by simp [Binary.apply])
    · contradiction
  · split at h
    · rename_i x i zero
      obtain rfl := Nat.eq_of_beq_eq_true zero
      cases ha
      cases op <;> cases h <;> first
        | (rw [hb]; exact congrArg some (by simp [Binary.apply]))
        | exact congrArg some (by simp [Binary.apply])
    · contradiction
  · contradiction

end BtcLean.Impl.ISA.Tape
