import BtcLean.Impl.ISA.RV64.Reflect.SnapshotHolds

/-!
  # Symbolic execution of one RV64 instruction

  Checked claims:
  * If the symbolic step succeeds, the instruction has permission for its
    memory access, and the new description fits the new machine state.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word State Instruction execute readLE storeLE)
open BtcLean.Impl.ISA.Reflect

/-- The place of an access at a constant distance from a register. -/
def locate (shapes : List Shape) (v : Value) (disp : Word) (width : Nat) (write : Bool) :
    Result Place := match v with
  | .addr b off => Place.find b ((off + disp.toNat) % 0x10000000000000000) width write 0 shapes
  | _ => .fail 8

/-- The upper or lower word of the cell at a place. -/
def half (s : Snapshot) (q : Place) : Half := (s.cells.get q).half (Nat.ble 4 (q.offset % 8))

/-- Write a register if the value is known. -/
def write (s : Snapshot) (width d : Nat) (v : Result Value) : Result Snapshot :=
  v.bind fun v => v.force fun v => .ok (s.put width d v)

/-- Replace a cell and move to the next instruction. -/
def store (s : Snapshot) (width : Nat) (q : Place) (c : Cell) : Snapshot :=
  c.force fun c => ⟨s.pc + width, s.regs, s.cells.set q c⟩

/-- Execute one instruction of `width` bytes. -/
def step (t : Table) (shapes : List Shape) (op : Instruction) (width : Nat) (s : Snapshot) :
    Result Snapshot := match op with
  | .addi d a v => write s width d (Value.plus t (s.reg a) (.addr 0 v.toNat))
  | .add d a b => write s width d (Value.plus t (s.reg a) (s.reg b))
  | .addiw d a v => write s width d (Value.add t .signed (s.reg a) (.addr 0 v.toNat))
  | .addw d a b => write s width d (Value.add t .signed (s.reg a) (s.reg b))
  | .subw d a b => write s width d (Value.sub t .signed (s.reg a) (s.reg b))
  | .auipc d v => .ok (s.put width d (.addr 0 ((s.pc + v.toNat) % 0x10000000000000000)))
  | .lui d v => .ok (s.put width d (.addr 0 v.toNat))
  | .andi d a v => write s width d (Value.bitwise t Nat.land (s.reg a) (.addr 0 v.toNat))
  | .ori d a v => write s width d (Value.bitwise t Nat.lor (s.reg a) (.addr 0 v.toNat))
  | .xori d a v => write s width d (Value.bitwise t Nat.xor (s.reg a) (.addr 0 v.toNat))
  | .band d a b => write s width d (Value.bitwise t Nat.land (s.reg a) (s.reg b))
  | .bor d a b => write s width d (Value.bitwise t Nat.lor (s.reg a) (s.reg b))
  | .bxor d a b => match (s.reg a).same (s.reg b) with
    | true => .ok (s.put width d (.addr 0 0))
    | false => write s width d (Value.bitwise t Nat.xor (s.reg a) (s.reg b))
  | .slliw d a n => match Nat.blt n 32 with
    | true => write s width d
        (Value.turn t .signed ((32 - n) % 32) (Bits.ones <<< n % 0x100000000) (s.reg a))
    | false => .fail 13
  | .srliw d a n => write s width d (Value.turn t .signed n (Bits.ones >>> n) (s.reg a))
  | .slli d a n => match Nat.blt n 32 with
    | true => write s width d
        (Value.turn t .loose ((32 - n) % 32) (Bits.ones <<< n % 0x100000000) (s.reg a))
    | false => .fail 13
  | .srli d a n => match (s.reg a).mode with
    | .zero => write s width d (Value.turn t .zero n (Bits.ones >>> n) (s.reg a))
    | _ => .fail 14
  | .load d a n v => match n with
    | 8 => (locate shapes (s.reg a) v 8 false).bind fun q =>
        write s width d (.ok (s.cells.get q).load)
    | 4 => (locate shapes (s.reg a) v 4 false).bind fun q =>
        write s width d (.ok ((half s q).load .zero))
    | 1 => (locate shapes (s.reg a) v 1 false).bind fun q =>
        write s width d ((half s q).loadByte t .signed (q.offset % 8 % 4))
    | _ => .fail 9
  | .lw d a v => (locate shapes (s.reg a) v 4 false).bind fun q =>
      write s width d (.ok ((half s q).load .signed))
  | .sd a b v => (locate shapes (s.reg a) v 8 true).bind fun q =>
      .ok (store s width q (.whole (s.reg b)))
  | .sw a b v => (locate shapes (s.reg a) v 4 true).bind fun q =>
      (s.reg b).expr.bind fun e =>
        .ok (store s width q ((s.cells.get q).setHalf (Nat.ble 4 (q.offset % 8)) (.some e)))
  | .sb a b v => (locate shapes (s.reg a) v 1 true).bind fun q =>
      (s.reg b).expr.bind fun e => ((half s q).store t (q.offset % 8 % 4) e).bind fun h =>
        .ok (store s width q ((s.cells.get q).setHalf (Nat.ble 4 (q.offset % 8)) h))
  | .jal d v =>
      let next := s.put width d (.addr 0 (s.pc + width))
      .ok ⟨(s.pc + v.toNat) % 0x10000000000000000, next.regs, next.cells⟩
  | .jalr d a v => match s.reg a with
    | .addr 0 off =>
      let next := s.put width d (.addr 0 (s.pc + width))
      let target := (off + v.toNat) % 0x10000000000000000
      match (target % 2).beq 0 with
      | true => .ok ⟨target, next.regs, next.cells⟩
      | false => .fail 10
    | _ => .fail 11
  | _ => .fail 12

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {s s' : Snapshot}
  {u : State} {op : Instruction} {width : Nat} {q : Place} {v disp x : Word}

private theorem imm_holds (v : Word) : (Value.addr 0 v.toNat).Holds t A v := by
  rw [Value.Holds, A.origin, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (BitVec.zero_add v).symm

/-- A written register has the new value. -/
theorem write_holds {d : Nat} {r : Result Value} (held : s.Holds t A shapes u)
    (h : write s width d r = .ok s') (new : ∀ v, r = .ok v → v.Holds t A x) :
    s'.Holds t A shapes
      ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d x, u.mem⟩ := by
  obtain ⟨v, eq, h⟩ := Result.of_bind h
  rw [Value.force_eq] at h
  cases h
  exact Snapshot.put_holds held (new v eq) width d

/-- The address of a located access. -/
private theorem locate_valid {a : Value} {width : Nat} {write : Bool} (fits : a.Holds t A x)
    (h : locate shapes a disp width write = .ok q) : ∃ base off s,
      Place.Valid shapes base off width write q s ∧
      x + disp = s.start A + BitVec.ofNat 64 q.offset := by
  unfold locate at h
  split at h
  · obtain ⟨s, valid⟩ := Place.find_valid (all := shapes) (by simp) h
    refine ⟨_, _, s, valid, ?_⟩
    rename_i b off
    rw [Value.Holds] at fits
    rw [fits, Shape.start, valid.base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← valid.offset]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  · contradiction

private theorem load_access (layout : Layout A p shapes) {a n : Nat}
    (held : s.Holds t A shapes u)
    (h : locate shapes (s.reg a) disp n false = .ok q) :
    DataAccess p.readable (Btcd.RiscV.reg u.regs a + disp) n := by
  obtain ⟨_, _, r, valid, eq⟩ := locate_valid (held.regs a) h
  rw [eq]
  exact (Cells.access layout valid).1

private theorem store_access (layout : Layout A p shapes) {a n : Nat}
    (held : s.Holds t A shapes u)
    (h : locate shapes (s.reg a) disp n true = .ok q) :
    DataAccess p.writable (Btcd.RiscV.reg u.regs a + disp) n := by
  obtain ⟨_, _, r, valid, eq⟩ := locate_valid (held.regs a) h
  rw [eq]
  exact (Cells.access layout valid).2 rfl

private theorem inside {n : Nat} {base off : Nat} {w : Bool} {r : Shape}
    (valid : Place.Valid shapes base off n w q r) : n = 4 → q.offset % 8 % 4 = 0 := by
  rintro rfl
  have := valid.part
  omega

private theorem half_word (held : s.Holds t A shapes u) {a : Nat}
    (h : locate shapes (s.reg a) disp 4 false = .ok q) :
    ∃ y, (half s q).Holds t A y ∧
      readLE u.mem (Btcd.RiscV.reg u.regs a + disp) 4 = y.setWidth 64 := by
  obtain ⟨_, _, r, valid, eq⟩ := locate_valid (held.regs a) h
  refine ⟨_, Cell.half_holds (Cells.get_holds held.cells (by decide) valid.toInside) _, ?_⟩
  rw [eq, Cells.read_around valid.toInside, Cell.read_half _ _ (Nat.mod_lt _ (by decide))
    (inside valid rfl)]
  rfl

private theorem half_byte (held : s.Holds t A shapes u) {a : Nat}
    (h : locate shapes (s.reg a) disp 1 false = .ok q) :
    ∃ y, (half s q).Holds t A y ∧ readLE u.mem (Btcd.RiscV.reg u.regs a + disp) 1 =
      (y >>> (8 * (q.offset % 8 % 4)) &&& 0xff).setWidth 64 := by
  obtain ⟨_, _, r, valid, eq⟩ := locate_valid (held.regs a) h
  refine ⟨_, Cell.half_holds (Cells.get_holds held.cells (by decide) valid.toInside) _, ?_⟩
  rw [eq, Cells.read_around valid.toInside, Cell.read_byte _ _ (Nat.mod_lt _ (by decide))]
  rfl

private theorem whole_word (held : s.Holds t A shapes u) {a : Nat}
    (h : locate shapes (s.reg a) disp 8 false = .ok q) :
    (s.cells.get q).load.Holds t A (readLE u.mem (Btcd.RiscV.reg u.regs a + disp) 8) := by
  obtain ⟨_, _, r, valid, eq⟩ := locate_valid (held.regs a) h
  have := Cell.load_holds (Cells.get_holds held.cells (by decide) valid.toInside)
  rwa [eq, Cells.read_around valid.toInside, valid.part, BitVec.add_zero]

private theorem store_holds (layout : Layout A p shapes) (held : s.Holds t A shapes u)
    {a n width : Nat} {c : Cell} (pos : 0 < n) (small : n ∣ 8)
    (h : locate shapes (s.reg a) disp n true = .ok q)
    (new : ∀ m b, q.offset % 8 % n = 0 → (s.cells.get q).Holds t A (readLE m b 8) → c.Holds t A
      (readLE (storeLE n m (b + BitVec.ofNat 64 (q.offset % 8)) v) b 8)) :
    (store s width q c).Holds t A shapes ⟨u.pc + BitVec.ofNat 64 width, u.regs,
      storeLE n u.mem (Btcd.RiscV.reg u.regs a + disp) v⟩ := by
  obtain ⟨_, _, r, valid, eq⟩ := locate_valid (held.regs a) h
  rw [store, Cell.force_eq]
  refine ⟨by simp [held.pc, BitVec.ofNat_add], held.regs, ?_⟩
  rw [eq]
  obtain ⟨k, hk⟩ := small
  have part := valid.part
  have bound : q.offset % 8 % n = 0 := by
    rw [hk, Nat.mod_mul_right_mod]
    exact part
  refine Cells.set_holds layout held.cells v valid.toInside pos ?_
    (new _ _ bound (Cells.get_holds held.cells pos valid.toInside))
  have lt : q.offset % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero bound
  rw [hj] at lt ⊢
  have : j < k := by
    rw [hk] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  calc n * j + n = n * (j + 1) := by rw [Nat.mul_succ]
    _ ≤ n * k := Nat.mul_le_mul_left _ this
    _ = 8 := hk.symm

/-- A shift to the left is a rotation with a mask. -/
theorem left_mask {n : Nat} (y : BitVec 32) (lt : n < 32) :
    BitVec.ofNat 32 (Bits.ones <<< n % 0x100000000) &&& y.rotateRight ((32 - n) % 32) =
      y <<< n := by
  interval_cases n <;> simp only [Bits.ones] <;> bv_decide

/-- A shift to the right is a rotation with a mask. -/
theorem right_mask {n : Nat} (y : BitVec 32) (lt : n < 32) :
    BitVec.ofNat 32 (Bits.ones >>> n) &&& y.rotateRight n = y >>> n := by
  interval_cases n <;> simp only [Bits.ones] <;> bv_decide

/-- A sign-extended word. -/
theorem signed_word (y : BitVec 32) : Mode.signed.Holds y (y.signExtend 64) := rfl

private theorem shifted_low (y : Word) (n : Nat) :
    Mode.loose.Holds (y.truncate 32 <<< n) (y <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp [lt]

private theorem shifted_whole {x : BitVec 32} {y : Word} (h : Mode.zero.Holds x y) (n : Nat) :
    Mode.zero.Holds (y.truncate 32 >>> n) (y >>> n) := by
  obtain rfl : y = x.setWidth 64 := h
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  by_cases inside : i < 32
  · simp [lt]
  · simp

/-- An offset from base zero is a number. -/
theorem known {b : Nat} (zero : b = 0) {off : Nat} (fits : (Value.addr b off).Holds t A x) :
    x = BitVec.ofNat 64 off := by
  subst zero
  exact Value.constant_holds rfl fits

private theorem even_word {n : Nat} (even : n % 2 = 0) :
    BitVec.ofNat 64 n &&& ~~~1 = BitVec.ofNat 64 n := by
  have low : (BitVec.ofNat 64 n) &&& 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change n % 2 ^ 64 &&& 1 = 0
    rw [Nat.and_one_is_mod]
    omega
  generalize BitVec.ofNat 64 n = y at low ⊢
  bv_decide

/-- A successful symbolic step describes the machine step. -/
theorem step_holds (ready : t.Ready) (layout : Layout A p shapes) (held : s.Holds t A shapes u)
    (h : step t shapes op width s = .ok s') :
    Allowed p u.regs op ∧ s'.Holds t A shapes (execute op width u) := by
  have pcs : BitVec.ofNat 64 (s.pc + width) = u.pc + BitVec.ofNat 64 width := by
    rw [held.pc, BitVec.ofNat_add]
  have link : (Value.addr 0 (s.pc + width)).Holds t A (u.pc + BitVec.ofNat 64 width) := by
    rw [Value.Holds, A.origin, pcs]
    exact (BitVec.zero_add _).symm
  cases op <;> try contradiction
  case addi d a v =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.plus_holds ready eq (held.regs a) (imm_holds v)⟩
  case add d a b =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.plus_holds ready eq (held.regs a) (held.regs b)⟩
  case addiw d a v =>
    refine ⟨trivial, write_holds held h fun w eq =>
      Value.add_holds ready eq (held.regs a) (imm_holds v) ?_⟩
    rw [Mode.Holds]
    generalize Btcd.RiscV.reg u.regs a = y
    bv_decide
  case addw d a b =>
    refine ⟨trivial, write_holds held h fun w eq =>
      Value.add_holds ready eq (held.regs a) (held.regs b) ?_⟩
    rw [Mode.Holds]
    generalize Btcd.RiscV.reg u.regs a = y
    generalize Btcd.RiscV.reg u.regs b = z
    bv_decide
  case subw d a b =>
    refine ⟨trivial, write_holds held h fun w eq =>
      Value.sub_holds ready eq (held.regs a) (held.regs b) ?_⟩
    rw [Mode.Holds]
    generalize Btcd.RiscV.reg u.regs a = y
    generalize Btcd.RiscV.reg u.regs b = z
    bv_decide
  case auipc d v =>
    cases h
    refine ⟨trivial, Snapshot.put_holds held ?_ width d⟩
    rw [Value.Holds, A.origin, held.pc]
    apply BitVec.eq_of_toNat_eq
    simp
  case lui d v =>
    cases h
    exact ⟨trivial, Snapshot.put_holds held (imm_holds v) width d⟩
  case andi d a v =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.and_holds eq (held.regs a) (imm_holds v)⟩
  case ori d a v =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.or_holds eq (held.regs a) (imm_holds v)⟩
  case xori d a v =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.xor_holds eq (held.regs a) (imm_holds v)⟩
  case band d a b =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.and_holds eq (held.regs a) (held.regs b)⟩
  case bor d a b =>
    exact ⟨trivial, write_holds held h fun w eq =>
      Value.or_holds eq (held.regs a) (held.regs b)⟩
  case bxor d a b =>
    unfold step at h
    dsimp only at h
    split at h
    · rename_i same
      cases h
      refine ⟨trivial, Snapshot.put_holds held ?_ width d⟩
      rw [Value.same_eq same (held.regs a) (held.regs b), BitVec.xor_self]
      exact imm_holds 0
    · exact ⟨trivial, write_holds held h fun w eq =>
        Value.xor_holds eq (held.regs a) (held.regs b)⟩
  case slliw d a n =>
    unfold step at h
    dsimp only at h
    split at h
    · rename_i small
      refine ⟨trivial, write_holds held h fun w eq =>
        Value.turn_holds eq (held.regs a) fun lt => ?_⟩
      rw [left_mask _ (Nat.blt_eq.mp small)]
      exact signed_word _
    · contradiction
  case slli d a n =>
    unfold step at h
    dsimp only at h
    split at h
    · rename_i small
      refine ⟨trivial, write_holds held h fun w eq =>
        Value.turn_holds eq (held.regs a) fun lt => ?_⟩
      rw [left_mask _ (Nat.blt_eq.mp small)]
      exact shifted_low _ _
    · contradiction
  case srliw d a n =>
    refine ⟨trivial, write_holds held h fun w eq =>
      Value.turn_holds eq (held.regs a) fun lt => ?_⟩
    rw [right_mask _ lt]
    exact signed_word _
  case srli d a n =>
    unfold step at h
    dsimp only at h
    split at h
    · rename_i mode
      refine ⟨trivial, write_holds held h fun w eq =>
        Value.turn_holds eq (held.regs a) fun lt => ?_⟩
      obtain ⟨e, word, _⟩ := Result.of_bind eq
      have whole := Value.expr_holds word (held.regs a)
      rw [mode] at whole
      rw [right_mask _ lt]
      exact shifted_whole whole n
    · contradiction
  case load d a n v =>
    unfold step at h
    dsimp only at h
    split at h
    · obtain ⟨q, place, h⟩ := Result.of_bind h
      exact ⟨load_access layout held place, write_holds held h fun w eq => by
        cases eq
        exact whole_word held place⟩
    · obtain ⟨q, place, h⟩ := Result.of_bind h
      obtain ⟨y, fits, eq⟩ := half_word held place
      exact ⟨load_access layout held place, write_holds held h fun w same => by
        cases same
        exact Half.load_holds (m := .zero) fits eq⟩
    · obtain ⟨q, place, h⟩ := Result.of_bind h
      obtain ⟨y, fits, eq⟩ := half_byte held place
      refine ⟨load_access layout held place, write_holds held h fun w loaded =>
        Half.loadByte_holds fits loaded ?_⟩
      rw [eq, Mode.Holds]
      generalize y >>> (8 * (q.offset % 8 % 4)) = z
      bv_decide
    · contradiction
  case lw d a v =>
    obtain ⟨q, place, h⟩ := Result.of_bind h
    obtain ⟨y, fits, eq⟩ := half_word held place
    refine ⟨load_access layout held place, write_holds held h fun w same => ?_⟩
    cases same
    refine Half.load_holds fits ?_
    rw [eq, Mode.Holds]
    bv_decide
  case sd a b v =>
    obtain ⟨q, place, h⟩ := Result.of_bind h
    cases h
    refine ⟨store_access layout held place, store_holds layout held (n := 8) (by decide)
      (by decide) place fun m b' part _ => ?_⟩
    rw [Nat.mod_mod] at part
    rw [part, BitVec.add_zero, Btcd.RiscV.readLE_store64]
    exact held.regs b
  case sw a b v =>
    obtain ⟨q, place, h⟩ := Result.of_bind h
    obtain ⟨e, word, h⟩ := Result.of_bind h
    cases h
    refine ⟨store_access layout held place, store_holds layout held (n := 4) (by decide)
      (by decide) place fun m b' part old => ?_⟩
    have words := Cell.store_half m b' (Btcd.RiscV.reg u.regs b)
      (Nat.mod_lt q.offset (by decide)) part
    refine Cell.setHalf_holds old ?_ words.2
    rw [words.1]
    exact Value.expr_low word (held.regs b)
  case sb a b v =>
    obtain ⟨q, place, h⟩ := Result.of_bind h
    obtain ⟨e, word, h⟩ := Result.of_bind h
    obtain ⟨c, stored, h⟩ := Result.of_bind h
    cases h
    refine ⟨store_access layout held place, store_holds layout held (n := 1) (by decide)
      (by decide) place fun m b' _ old => ?_⟩
    have bytes := Cell.store_byte m b' (Btcd.RiscV.reg u.regs b) (Nat.mod_lt q.offset (by decide))
    refine Cell.setHalf_holds old ?_ bytes.2
    rw [bytes.1, Value.expr_low word (held.regs b)]
    exact Half.store_holds (Nat.mod_lt _ (by decide)) (Cell.half_holds old _) stored
  case jal d v =>
    cases h
    have next := Snapshot.put_holds held link width d
    refine ⟨trivial, ?_, next.regs, next.cells⟩
    change u.pc + v = _
    rw [held.pc]
    apply BitVec.eq_of_toNat_eq
    simp
  case jalr d a v =>
    unfold step at h
    dsimp only at h
    split at h
    · rename_i off eq
      split at h
      · rename_i even
        cases h
        have next := Snapshot.put_holds held link width d
        refine ⟨trivial, ?_, next.regs, next.cells⟩
        have target := held.regs a
        rw [eq] at target
        change (Btcd.RiscV.reg u.regs a + v) &&& ~~~1 = _
        have sum : Btcd.RiscV.reg u.regs a + v =
            BitVec.ofNat 64 ((off + v.toNat) % 0x10000000000000000) := by
          rw [known rfl target]
          apply BitVec.eq_of_toNat_eq
          simp
        rw [sum]
        exact even_word (Nat.eq_of_beq_eq_true even)
      · contradiction
    · contradiction

end BtcLean.Impl.ISA.RV64.Reflect
