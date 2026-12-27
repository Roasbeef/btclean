import BtcLean.Impl.ISA.RV64.Tape.Recipes
import BtcLean.Impl.ISA.RV64.Tape.View

/-!
  # Symbolic execution of one RV64 instruction for 64-bit arithmetic

  Checked claims:
  * If the symbolic step succeeds, the instruction has permission for its memory access, and the
    new description fits the new machine state.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word State Instruction execute readLE storeLE)
open BtcLean.Impl.ISA.Reflect (Shape Place Layout Result forceNat forceNat_eq)
open BtcLean.Impl.ISA.Tape

/-- The place of an access at a constant distance from a register. -/
def locate (shapes : List Shape) (v : Content) (disp : Word) (width : Nat) (write : Bool) :
    Result Place := match v with
  | .addr b off => Place.find b ((off + disp.toNat) % 0x10000000000000000) width write 0 shapes
  | _ => .fail 8

/-- The destination, the address register, the width and the displacement of a load, and the
computation with the loaded bytes. -/
def loads : Instruction → Option (Nat × Nat × Nat × Word × Recipe)
  | .load d a n v => some (d, a, n, v, .reg 0)
  | .lw d a v => some (d, a, 4, v, low (.reg 0))
  | .lb d a v => some (d, a, 1, v, .op .rightSigned (.op .left (.reg 0) (.num 56)) (.num 56))
  | _ => none

/-- The address register, the source, the width and the displacement of a store. -/
def stores : Instruction → Option (Nat × Nat × Nat × Word)
  | .sb a b v => some (a, b, 1, v)
  | .sh a b v => some (a, b, 2, v)
  | .sw a b v => some (a, b, 4, v)
  | .sd a b v => some (a, b, 8, v)
  | _ => none

/-- Write the result of a computation to a register. -/
def write (s : View) (width d : Nat) (r : Log × Content) : Result (Log × View) :=
  Log.next r fun t c => c.force fun c => .ok (t, s.put width d c)

/-- Load from memory. -/
def load (t : Log) (shapes : List Shape) (width : Nat) (s : View) :
    Nat × Nat × Nat × Word × Recipe → Result (Log × View)
  | (d, a, n, v, e) => (locate shapes (s.reg a) v n false).bind fun q =>
    match Nat.blt 0 n && Nat.ble (q.offset % 8 + n) 8 with
    | true => write s width d (Log.next (s.slots.load t q n) fun t x => e.eval t fun _ => x)
    | false => .fail 9

/-- Store to memory. -/
def store (t : Log) (shapes : List Shape) (width : Nat) (s : View) :
    Nat × Nat × Nat × Word → Result (Log × View)
  | (a, b, n, v) => (locate shapes (s.reg a) v n true).bind fun q =>
    match Nat.blt 0 n && Nat.ble (q.offset % 8 + n) 8 with
    | true => Log.next (s.slots.store t q n (s.reg b)) fun t slots =>
        .ok (t, ⟨s.pc + width, s.regs, slots⟩)
    | false => .fail 9

/-- Execute one instruction that is no branch. -/
def step (t : Log) (shapes : List Shape) (op : Instruction) (width : Nat) (s : View) :
    Result (Log × View) := match recipe op with
  | some (d, e) => write s width d (e.eval t s.reg)
  | none => match loads op with
    | some r => load t shapes width s r
    | none => match stores op with
      | some r => store t shapes width s r
      | none => match op with
        | .auipc d v => forceNat ((s.pc + v.toNat) % 0x10000000000000000) fun a =>
            .ok (t, s.put width d (.addr 0 a))
        | .fence => .ok (t, ⟨s.pc + width, s.regs, s.slots⟩)
        | .jal d v =>
          let next := s.put width d (.addr 0 (s.pc + width))
          .ok (t, ⟨(s.pc + v.toNat) % 0x10000000000000000, next.regs, next.slots⟩)
        | _ => .fail 12

/-- Execute one added instruction. -/
def stepExtra (t : Log) (op : Wide.Extra) (width : Nat) (s : View) : Result (Log × View) :=
  match recipeExtra op with
  | some (d, e) => write s width d (e.eval t s.reg)
  | none => .fail 13

variable {W : World} {t t' : Log} {p : Permissions} {shapes : List Shape} {s s' : View}
  {u : State} {op : Instruction} {width d : Nat} {q : Place} {v disp x : Word}

theorem write_grows {r : Log × Content} (h : write s width d r = .ok (t', s'))
    (more : t.Grows r.1) : t.Grows t' := by
  unfold write Log.next at h
  dsimp only at h
  rw [Content.force_eq] at h
  cases h
  exact more

/-- A successful step continues the log. -/
theorem step_grows (h : step t shapes op width s = .ok (t', s')) : t.Grows t' := by
  unfold step at h
  split at h
  · exact write_grows h (Recipe.eval_grows _)
  · split at h
    · rename_i r _
      obtain ⟨d, a, n, v, e⟩ := r
      obtain ⟨q, -, h⟩ := Result.of_bind h
      split at h
      · exact write_grows h (.next Slots.load_grows (Recipe.eval_grows _))
      · contradiction
    · split at h
      · rename_i r _
        obtain ⟨a, b, n, v⟩ := r
        obtain ⟨q, -, h⟩ := Result.of_bind h
        split at h
        · unfold Log.next at h
          cases h
          exact Slots.store_grows
        · contradiction
      · split at h
        · rw [forceNat_eq] at h
          cases h
          exact .refl
        · cases h
          exact .refl
        · cases h
          exact .refl
        · contradiction

theorem stepExtra_grows {op : Wide.Extra} (h : stepExtra t op width s = .ok (t', s')) :
    t.Grows t' := by
  unfold stepExtra at h
  split at h
  · exact write_grows h (Recipe.eval_grows _)
  · contradiction

/-- A written register has the new value. -/
theorem write_holds {r : Log × Content} (held : s.Holds W t shapes u)
    (h : write s width d r = .ok (t', s')) (new : Content.Gives W t r x) :
    s'.Holds W t' shapes
      ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d x, u.mem⟩ := by
  unfold write Log.next at h
  dsimp only at h
  rw [Content.force_eq] at h
  cases h
  exact View.put_holds (held.later new.more) new.holds width d

/-- The address of a located access. -/
theorem locate_valid {a : Content} {n : Nat} {write : Bool} (fits : a.Holds W t x)
    (h : locate shapes a disp n write = .ok q) : ∃ base off s,
      Place.Valid shapes base off n write q s ∧
      x + disp = s.start W.place + BitVec.ofNat 64 q.offset := by
  unfold locate at h
  split at h
  · obtain ⟨s, valid⟩ := Place.find_valid (all := shapes) (by simp) h
    refine ⟨_, _, s, valid, ?_⟩
    rename_i b off
    rw [Content.Holds] at fits
    rw [fits, Shape.start, valid.base, BitVec.add_assoc]
    change _ = W.base b + _ + _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← valid.offset]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  · contradiction

/-- A successful load. -/
theorem load_holds {a n : Nat} {e : Recipe} (layout : Layout W.place p shapes)
    (sound : t.Sound W.inputs) (held : s.Holds W t shapes u)
    (h : load t shapes width s (d, a, n, v, e) = .ok (t', s')) :
    DataAccess p.readable (Btcd.RiscV.reg u.regs a + v) n ∧ s'.Holds W t' shapes
      ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d
        (e.value fun _ => readLE u.mem (Btcd.RiscV.reg u.regs a + v) n), u.mem⟩ := by
  obtain ⟨q, found, h⟩ := Result.of_bind h
  obtain ⟨base, off, shape, valid, at_⟩ := locate_valid (held.regs a) found
  split at h
  · rename_i fine
    rw [Bool.and_eq_true] at fine
    refine ⟨at_ ▸ (Reflect.Cells.access layout valid).1, write_holds held h ?_⟩
    refine (Slots.load_gives sound held.slots (Nat.blt_eq.mp fine.1) valid.toInside
      (Nat.ble_eq.mp fine.2)).next fun _ sound x => ?_
    rw [at_]
    exact e.eval_gives sound fun _ => x
  · contradiction

/-- A successful store. -/
theorem store_holds {a b n : Nat} (layout : Layout W.place p shapes)
    (sound : t.Sound W.inputs) (held : s.Holds W t shapes u)
    (h : store t shapes width s (a, b, n, v) = .ok (t', s')) :
    DataAccess p.writable (Btcd.RiscV.reg u.regs a + v) n ∧ s'.Holds W t' shapes
      ⟨u.pc + BitVec.ofNat 64 width, u.regs,
        storeLE n u.mem (Btcd.RiscV.reg u.regs a + v) (Btcd.RiscV.reg u.regs b)⟩ := by
  obtain ⟨q, found, h⟩ := Result.of_bind h
  obtain ⟨base, off, shape, valid, at_⟩ := locate_valid (held.regs a) found
  split at h
  · rename_i fine
    rw [Bool.and_eq_true] at fine
    refine ⟨at_ ▸ (Reflect.Cells.access layout valid).2 rfl, ?_⟩
    obtain ⟨more, sound', slots⟩ := Slots.store_gives layout sound held.slots (held.regs b)
      (Nat.blt_eq.mp fine.1) valid.toInside (Nat.ble_eq.mp fine.2)
    unfold Log.next at h
    cases h
    rw [at_]
    exact ⟨by simp [held.pc, BitVec.ofNat_add], fun i => (held.regs i).later more, slots⟩
  · contradiction

private theorem byte_eq (m : Btcd.RiscV.Memory) (x : Word) : (m x).signExtend 64 =
    ((readLE m x 1) <<< 56).sshiftRight 56 := by
  have : readLE m x 1 = (m x).setWidth 64 := by simp [readLE]
  rw [this]
  generalize m x = b
  bv_decide

/-- A load writes the value of its recipe. -/
theorem loads_execute {a n : Nat} {e : Recipe} (h : loads op = some (d, a, n, v, e)) :
    (DataAccess p.readable (Btcd.RiscV.reg u.regs a + v) n → Allowed p u.regs op) ∧
    execute op width u = ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d
      (e.value fun _ => readLE u.mem (Btcd.RiscV.reg u.regs a + v) n), u.mem⟩ := by
  cases op <;> cases h
  case load => exact ⟨id, rfl⟩
  case lw =>
    exact ⟨id, congrArg (fun x => State.mk _ (Btcd.RiscV.put u.regs d x) u.mem)
      (low_value (.reg 0) fun _ => readLE u.mem _ 4)⟩
  case lb =>
    exact ⟨id, congrArg (fun x => State.mk _ (Btcd.RiscV.put u.regs d x) u.mem) (byte_eq u.mem _)⟩

/-- A store writes the low bytes of a register. -/
theorem stores_execute {a b n : Nat} (h : stores op = some (a, b, n, v)) :
    (DataAccess p.writable (Btcd.RiscV.reg u.regs a + v) n → Allowed p u.regs op) ∧
    execute op width u = ⟨u.pc + BitVec.ofNat 64 width, u.regs,
      storeLE n u.mem (Btcd.RiscV.reg u.regs a + v) (Btcd.RiscV.reg u.regs b)⟩ := by
  cases op <;> cases h <;> exact ⟨id, rfl⟩

/-- A successful step describes the machine step. -/
theorem step_holds (layout : Layout W.place p shapes) (sound : t.Sound W.inputs)
    (held : s.Holds W t shapes u) (h : step t shapes op width s = .ok (t', s')) :
    Allowed p u.regs op ∧ s'.Holds W t' shapes (execute op width u) := by
  unfold step at h
  split at h
  · rename_i d e eq
    obtain ⟨allowed, run⟩ := recipe_execute (p := p) (u := u) (width := width) eq
    rw [run]
    exact ⟨allowed, write_holds held h (e.eval_gives sound held.regs)⟩
  · split at h
    · rename_i r eq
      obtain ⟨d, a, n, v, e⟩ := r
      obtain ⟨allowed, run⟩ := loads_execute (p := p) (u := u) (width := width) eq
      obtain ⟨access, next⟩ := load_holds layout sound held h
      rw [run]
      exact ⟨allowed access, next⟩
    · split at h
      · rename_i r eq
        obtain ⟨a, b, n, v⟩ := r
        obtain ⟨allowed, run⟩ := stores_execute (p := p) (u := u) (width := width) eq
        obtain ⟨access, next⟩ := store_holds layout sound held h
        rw [run]
        exact ⟨allowed access, next⟩
      · have constant {a : Word} {n : Nat} (eq : a = BitVec.ofNat 64 n) :
            (Content.addr 0 n).Holds W t a := eq ▸ Content.const_holds n
        have there (v : Word) : u.pc + v =
            BitVec.ofNat 64 ((s.pc + v.toNat) % 0x10000000000000000) := by
          rw [held.pc]
          apply BitVec.eq_of_toNat_eq
          simp
        have after : u.pc + BitVec.ofNat 64 width = BitVec.ofNat 64 (s.pc + width) := by
          rw [held.pc, BitVec.ofNat_add]
        split at h
        · rename_i d v _ _ _
          rw [forceNat_eq] at h
          cases h
          exact ⟨trivial, View.put_holds held (constant (there v)) width d⟩
        · cases h
          exact ⟨trivial, after, held.regs, held.slots⟩
        · rename_i d v _ _ _
          cases h
          have next := View.put_holds held (constant after) width d
          exact ⟨trivial, there v, next.regs, next.slots⟩
        · contradiction

/-- A successful step of an added instruction describes the machine step. -/
theorem stepExtra_holds {op : Wide.Extra} (sound : t.Sound W.inputs)
    (held : s.Holds W t shapes u) (h : stepExtra t op width s = .ok (t', s')) :
    Wide.Allowed p u.regs op ∧ s'.Holds W t' shapes (Wide.execute op width u) := by
  unfold stepExtra at h
  split at h
  · rename_i d e eq
    obtain ⟨allowed, run⟩ := recipeExtra_execute (p := p) (u := u) (width := width) eq
    rw [run]
    exact ⟨allowed, write_holds held h (e.eval_gives sound held.regs)⟩
  · contradiction

end BtcLean.Impl.ISA.RV64.Tape
