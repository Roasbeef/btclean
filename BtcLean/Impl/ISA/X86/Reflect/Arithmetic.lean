import BtcLean.Impl.ISA.X86.Reflect.Marks
import BtcLean.Impl.ISA.X86.Reflect.Number
import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # Symbolic arithmetic of the x86-64 machine

  An operation on known numbers is computed, together with its flags. The
  other operations act on words of 32 bits or on addresses.

  Checked claims:
  * The operations describe the results and the flags of the machine for every
    state that fits the operands.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect
open Wide (Alu Turn Status)

/-- The result of an operation that reads no carry. -/
def result {n : Nat} (x y : BitVec n) : Alu → BitVec n
  | .add | .adc => x + y
  | .or => x ||| y
  | .and => x &&& y
  | .xor => x ^^^ y
  | .sub | .sbb | .cmp => x - y

/-- The flags of an operation that reads no carry. -/
def status {n : Nat} (x y : BitVec n) : Alu → Status
  | .add | .adc => Wide.sum x y false
  | .or => Wide.logical (x ||| y)
  | .and => Wide.logical (x &&& y)
  | .xor => Wide.logical (x ^^^ y)
  | .sub | .sbb | .cmp => Wide.difference x y false

/-- The operation reads the carry flag. -/
def carries : Alu → Bool
  | .adc | .sbb => true
  | _ => false

/-- An operation on words or addresses. -/
def symbolic (t : Table) (n : Nat) (a b : Value) (op : Alu) : Result Value :=
  match n with
  | 32 => match op with
    | .add => Value.add t .zero a b
    | .sub => Value.sub t .zero a b
    | .or => bits32 t Nat.lor a b
    | .and => bits32 t Nat.land a b
    | .xor => bits32 t Nat.xor a b
    | _ => .fail 24
  | 64 => match op with
    | .add => Value.plus t a b
    | .sub => minus a b
    | .or => Value.bitwise t Nat.lor a b
    | .and => Value.bitwise t Nat.land a b
    | .xor => Value.bitwise t Nat.xor a b
    | _ => .fail 24
  | _ => .fail 25

/-- The result of an operation and its flags. The operands are known to be equal if `same`
is true. The result of a comparison is not used. -/
def arith (t : Table) (n : Nat) (same : Bool) (a b : Value) (op : Alu) : Result (Value × Marks) :=
  match number n a, number n b with
  | some x, some y =>
    .ok (.addr 0 (result (BitVec.ofNat n x) (BitVec.ofNat n y) op).toNat,
      .of (status (BitVec.ofNat n x) (BitVec.ofNat n y) op))
  | _, _ => match op, same || a.same b with
    | .cmp, true => .ok (.top, .full false true false false)
    | .sub, true => .ok (.addr 0 0, .full false true false false)
    | .xor, true => .ok (.addr 0 0, .full false true false false)
    | .cmp, false => .ok (.top, .none)
    | op, _ => (symbolic t n a b op).bind fun v => .ok (v, .none)

/-- A shift or rotation. -/
def spin (t : Table) (n k : Nat) (v : Value) (op : Turn) : Result Value :=
  match number n v with
  | some x => match op with
    | .shl => .ok (.addr 0 (BitVec.ofNat n x <<< k).toNat)
    | .shr => .ok (.addr 0 (BitVec.ofNat n x >>> k).toNat)
    | .sar => .ok (.addr 0 ((BitVec.ofNat n x).sshiftRight k).toNat)
    | .rol => .ok (.addr 0 ((BitVec.ofNat n x).rotateLeft k).toNat)
    | .ror => .ok (.addr 0 ((BitVec.ofNat n x).rotateRight k).toNat)
    | _ => .fail 26
  | none => match n, Nat.blt k 32 with
    | 32, true => match op with
      | .rol => Value.turn t .zero ((32 - k) % 32) Bits.ones v
      | .ror => Value.turn t .zero k Bits.ones v
      | .shl => Value.turn t .zero ((32 - k) % 32) (Bits.ones <<< k % 0x100000000) v
      | .shr => Value.turn t .zero k (Bits.ones >>> k) v
      | _ => .fail 26
    | _, _ => .fail 27

/-- The result of a shift or rotation without a carry. -/
def turned {n : Nat} (x : BitVec n) (k : Nat) : Turn → BitVec n
  | .shl => x <<< k
  | .shr => x >>> k
  | .sar => x.sshiftRight k
  | .rol => x.rotateLeft k
  | .ror => x.rotateRight k
  | _ => x

variable {t : Table} {A : Assignment} {a b v : Value} {x y w : Word} {n k : Nat} {op : Alu}
  {turn : Turn} {m : Marks} {same : Bool}

/-- An operation on words or addresses has its value on the machine. -/
theorem symbolic_holds (ready : t.Ready) (h : symbolic t n a b op = .ok v)
    (ha : a.Holds t A x) (hb : b.Holds t A y) :
    v.Holds t A ((result (x.setWidth n) (y.setWidth n) op).setWidth 64) := by
  unfold symbolic at h
  split at h
  · split at h
    · exact Value.add_holds ready h ha hb rfl
    · exact Value.sub_holds ready h ha hb rfl
    · exact bits32_holds .or h ha hb
    · exact bits32_holds .and h ha hb
    · exact bits32_holds .xor h ha hb
    · contradiction
  · simp only [BitVec.setWidth_eq]
    split at h
    · exact Value.plus_holds ready h ha hb
    · exact minus_holds h ha hb
    · exact Value.or_holds h ha hb
    · exact Value.and_holds h ha hb
    · exact Value.xor_holds h ha hb
    · contradiction
  · contradiction

private theorem equal_status (x : BitVec n) :
    Wide.difference x x false = ⟨false, true, false, false⟩ := by
  simp [Wide.difference]

/-- The result and the flags have their values on the machine. -/
theorem arith_holds (ready : t.Ready) (small : n ≤ 64) (h : arith t n same a b op = .ok (v, m))
    (ha : a.Holds t A x) (hb : b.Holds t A y) (equal : same = true → x = y) :
    (op ≠ .cmp → v.Holds t A ((result (x.setWidth n) (y.setWidth n) op).setWidth 64)) ∧
      m.Holds (status (x.setWidth n) (y.setWidth n) op).record := by
  unfold arith at h
  split at h
  · rename_i i j one two
    cases h
    rw [number_holds one ha small, number_holds two hb small]
    exact ⟨fun _ => constant n _, Marks.of_holds _⟩
  · have eq : (same || a.same b) = true → x = y := by
      rw [Bool.or_eq_true]
      rintro (h | h)
      · exact equal h
      · exact Value.same_eq h ha hb
    split at h
    · cases h
      rename_i one
      rw [eq one]
      exact ⟨fun ne => absurd rfl ne, by rw [status, equal_status]; rfl⟩
    · cases h
      rename_i one
      rw [eq one]
      refine ⟨fun _ => known ?_, by rw [status, equal_status]; rfl⟩
      simp [result]
    · cases h
      rename_i one
      rw [eq one]
      refine ⟨fun _ => known ?_, ?_⟩
      · simp [result]
      · simp [status, Wide.logical, Wide.Status.record, Marks.Holds]
    · cases h
      exact ⟨fun ne => absurd rfl ne, trivial⟩
    · obtain ⟨v', eq', h⟩ := Result.of_bind h
      cases h
      exact ⟨fun _ => symbolic_holds ready eq' ha hb, trivial⟩

private theorem left_turn (y : BitVec 32) (lt : k < 32) :
    BitVec.ofNat 32 Bits.ones &&& y.rotateRight ((32 - k) % 32) = y.rotateLeft k := by
  interval_cases k <;> simp only [Bits.ones] <;> bv_decide

/-- A shift or rotation has its value on the machine. -/
theorem spin_holds (small : n ≤ 64) (h : spin t n k a turn = .ok v) (ha : a.Holds t A x) :
    v.Holds t A ((turned (x.setWidth n) k turn).setWidth 64) := by
  unfold spin at h
  split at h
  · rename_i i one
    rw [number_holds one ha small]
    split at h <;> cases h <;> exact constant n _
  · split at h
    · rename_i lt _
      have lt := Nat.blt_eq.mp lt
      split at h
      · refine Value.turn_holds h ha fun _ => ?_
        rw [left_turn _ lt]
        rfl
      · refine Value.turn_holds h ha fun _ => ?_
        rw [show BitVec.ofNat 32 Bits.ones = BitVec.allOnes 32 by decide, BitVec.allOnes_and]
        rfl
      · refine Value.turn_holds h ha fun _ => ?_
        rw [left_mask _ lt]
        rfl
      · refine Value.turn_holds h ha fun _ => ?_
        rw [right_mask _ lt]
        rfl
      · contradiction
    · contradiction

variable {s : State} {d : Operand}

/-- The machine writes the result and its flags. -/
theorem alu_run {x y : BitVec n} (plain : carries op = false) (kept : op ≠ .cmp) :
    Wide.alu s n d x y op =
      some (Wide.finish s n d (result x y op) (status x y op).record) := by
  cases op <;> first | rfl | contradiction

/-- The machine writes the shifted value. -/
theorem turn_run {x : BitVec n} (h : spin t n k a turn = .ok v) :
    ∃ f, Wide.turn s n d x k turn = some (Wide.finish s n d (turned x k turn) f) := by
  cases turn
  case rcl | rcr =>
    unfold spin at h
    dsimp only at h
    split at h
    · contradiction
    · split at h <;> contradiction
  all_goals exact ⟨_, rfl⟩

end BtcLean.Impl.ISA.X86.Reflect
