import BtcLean.Impl.ISA.RV64.Reflect.Step
import BtcLean.Impl.ISA.RV64.WideMachine

/-!
  # Symbolic execution of counted loops and table lookups

  Go keeps the rounds of a hash function in loops with a counter. The counter,
  the offsets and the shift counts from a table are known numbers, so the
  symbolic step computes with them and decides the branches.

  Checked claims:
  * If the symbolic step succeeds, the instruction has permission for its
    memory access, and the new description fits the new machine state.
  * The same holds for shifts of words by a register.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word State Instruction execute)
open BtcLean.Impl.ISA.Reflect

/-- The number in a register, if it is known. -/
def number : Value → Option Nat
  | .addr 0 x => some (x % 0x10000000000000000)
  | _ => none

/-- The source registers of the operations that compute with known numbers. -/
def sources : Instruction → Option (Nat × Nat)
  | .sub _ a b | .beq a b _ | .bne a b _ | .bltu a b _ | .bgeu a b _ | .blt a b _ | .bge a b _ =>
    some (a, b)
  | .slli _ a _ | .andi _ a _ => some (a, 0)
  | _ => none

/-- The numbers in the source registers. -/
def operands (s : Snapshot) (op : Instruction) : Option (Nat × Nat) :=
  match sources op with
  | some (a, b) => match number (s.reg a), number (s.reg b) with
    | some x, some y => some (x, y)
    | _, _ => none
  | none => none

/-- The register and the result of an operation on numbers. -/
def fold (x y : Nat) : Instruction → Option (Nat × Nat)
  | .sub d _ _ => some (d, (x + (0x10000000000000000 - y)) % 0x10000000000000000)
  | .slli d _ n => some (d, x <<< n % 0x10000000000000000)
  | .andi d _ v => some (d, Nat.land x v.toNat)
  | _ => none

/-- The signed comparison of two numbers without a sign bit. -/
def below (x y : Nat) : Option Bool :=
  match Nat.blt x 0x8000000000000000 && Nat.blt y 0x8000000000000000 with
  | true => some (Nat.blt x y)
  | false => none

/-- The decision of a branch on numbers, and its distance. -/
def jump (x y : Nat) : Instruction → Option (Bool × Word)
  | .beq _ _ v => some (x.beq y, v)
  | .bne _ _ v => some (!x.beq y, v)
  | .bltu _ _ v => some (Nat.blt x y, v)
  | .bgeu _ _ v => some (Nat.ble y x, v)
  | .blt _ _ v => (below x y).map (·, v)
  | .bge _ _ v => (below x y).map (!·, v)
  | _ => none

/-- Execute one instruction. It computes with numbers if it can. -/
def wideStep (t : Table) (shapes : List Shape) (op : Instruction) (width : Nat) (s : Snapshot) :
    Result Snapshot := match operands s op with
  | some (x, y) => match fold x y op with
    | some (d, z) => .ok (s.put width d (.addr 0 z))
    | none => match jump x y op with
      | some (true, v) => .ok ⟨(s.pc + v.toNat) % 0x10000000000000000, s.regs, s.cells⟩
      | some (false, _) => .ok ⟨s.pc + width, s.regs, s.cells⟩
      | none => step t shapes op width s
  | none => step t shapes op width s

/-- Shift a word by a known number of bits. -/
def shiftStep (t : Table) (op : Wide.Extra) (width : Nat) (s : Snapshot) : Result Snapshot :=
  match op with
  | .sllw d a b => match number (s.reg b) with
    | some y => write s width d (Value.turn t .signed ((32 - y % 32) % 32)
        (Bits.ones <<< (y % 32) % 0x100000000) (s.reg a))
    | none => .fail 18
  | .srlw d a b => match number (s.reg b) with
    | some y => write s width d
        (Value.turn t .signed (y % 32) (Bits.ones >>> (y % 32)) (s.reg a))
    | none => .fail 18
  | _ => .fail 12

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {s s' : Snapshot}
  {u : State} {op : Instruction} {width x y : Nat} {w : Word}

private theorem number_holds {v : Value} (h : number v = some x) (fits : v.Holds t A w) :
    w = BitVec.ofNat 64 x ∧ x < 2 ^ 64 := by
  unfold number at h
  split at h
  · cases h
    rw [known rfl fits]
    refine ⟨?_, Nat.mod_lt _ (by decide)⟩
    apply BitVec.eq_of_toNat_eq
    simp
  · contradiction

private theorem operands_holds (held : s.Holds t A shapes u) (h : operands s op = some (x, y)) :
    ∃ a b, sources op = some (a, b) ∧
      (Btcd.RiscV.reg u.regs a = BitVec.ofNat 64 x ∧ x < 2 ^ 64) ∧
      (Btcd.RiscV.reg u.regs b = BitVec.ofNat 64 y ∧ y < 2 ^ 64) := by
  unfold operands at h
  split at h
  · rename_i a b eq
    split at h
    · rename_i one two
      cases h
      exact ⟨a, b, eq, number_holds one (held.regs a), number_holds two (held.regs b)⟩
    · contradiction
  · contradiction

private theorem below_holds {c : Bool} (h : below x y = some c) :
    c = decide ((BitVec.ofNat 64 x).toInt < (BitVec.ofNat 64 y).toInt) := by
  unfold below at h
  split at h
  · rename_i small
    cases h
    rw [Bool.and_eq_true] at small
    have one := Nat.blt_eq.mp small.1
    have two := Nat.blt_eq.mp small.2
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
    omega
  · contradiction

/-- A decided branch goes to the selected address. -/
private theorem jump_holds {a b : Nat} {taken : Bool} {v : Word} (regs : sources op = some (a, b))
    (ha : Btcd.RiscV.reg u.regs a = BitVec.ofNat 64 x ∧ x < 2 ^ 64)
    (hb : Btcd.RiscV.reg u.regs b = BitVec.ofNat 64 y ∧ y < 2 ^ 64)
    (h : jump x y op = some (taken, v)) : Allowed p u.regs op ∧ execute op width u =
      { u with pc := if taken then u.pc + v else u.pc + BitVec.ofNat 64 width } := by
  have low {n : Nat} (lt : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have done {c : Bool} (allowed : Allowed p u.regs op) (same : taken = c)
      (run : execute op width u =
        { u with pc := if c then u.pc + v else u.pc + BitVec.ofNat 64 width }) :
      Allowed p u.regs op ∧ execute op width u =
        { u with pc := if taken then u.pc + v else u.pc + BitVec.ofNat 64 width } := by
    subst same
    exact ⟨allowed, run⟩
  have equal : x.beq y = (Btcd.RiscV.reg u.regs a == Btcd.RiscV.reg u.regs b) := by
    rw [ha.1, hb.1, Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, ← BitVec.toNat_inj, low ha.2,
      low hb.2]
  cases op <;> cases regs
  case sub => cases h
  case slli => cases h
  case andi => cases h
  case beq v' =>
    cases h
    exact done trivial equal rfl
  case bne v' =>
    cases h
    refine done trivial ?_ rfl
    rw [equal]
    rfl
  case bltu v' =>
    cases h
    refine done trivial ?_ rfl
    rw [ha.1, hb.1, low ha.2, low hb.2, Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  case bgeu v' =>
    cases h
    refine done trivial ?_ rfl
    rw [ha.1, hb.1, low ha.2, low hb.2, Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  case blt v' =>
    obtain ⟨c, eq, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    refine done trivial ((below_holds eq).trans ?_) rfl
    rw [ha.1, hb.1]
  case bge v' =>
    obtain ⟨c, eq, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    refine done trivial ((congrArg (!·) (below_holds eq)).trans ?_) rfl
    rw [ha.1, hb.1, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_iff, Int.not_lt]

/-- A successful symbolic step describes the machine step. -/
theorem wideStep_holds (ready : t.Ready) (layout : Layout A p shapes)
    (held : s.Holds t A shapes u) (h : wideStep t shapes op width s = .ok s') :
    Allowed p u.regs op ∧ s'.Holds t A shapes (execute op width u) := by
  unfold wideStep at h
  split at h
  · rename_i x y eq
    obtain ⟨a, b, regs, ⟨ha, lx⟩, ⟨hb, ly⟩⟩ := operands_holds held eq
    split at h
    · rename_i d z result
      cases h
      have done (allowed : Allowed p u.regs op) (v : Word) (at_ : v = BitVec.ofNat 64 z)
          (run : execute op width u =
            ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d v, u.mem⟩) :
          Allowed p u.regs op ∧
            (s.put width d (.addr 0 z)).Holds t A shapes (execute op width u) := by
        rw [run]
        refine ⟨allowed, Snapshot.put_holds held ?_ width d⟩
        rw [Value.Holds, A.origin, at_]
        exact (BitVec.zero_add _).symm
      cases op <;> try contradiction
      case sub d' a' b' =>
        cases regs
        cases result
        refine done trivial _ ?_ rfl
        rw [ha, hb]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      case slli d' a' n =>
        cases regs
        cases result
        refine done trivial _ ?_ rfl
        rw [ha]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx]
        simp
      case andi d' a' v =>
        cases regs
        cases result
        refine done trivial _ ?_ rfl
        rw [ha]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx]
        exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left lx)).symm
    · split at h
      · rename_i v decision
        cases h
        obtain ⟨allowed, run⟩ := jump_holds (width := width) regs ⟨ha, lx⟩ ⟨hb, ly⟩ decision
        rw [run]
        refine ⟨allowed, ?_, held.regs, held.cells⟩
        rw [ite_eq_left rfl, held.pc]
        apply BitVec.eq_of_toNat_eq
        simp
      · rename_i decision
        cases h
        obtain ⟨allowed, run⟩ := jump_holds (width := width) regs ⟨ha, lx⟩ ⟨hb, ly⟩ decision
        rw [run]
        exact ⟨allowed, by simp [held.pc, BitVec.ofNat_add], held.regs, held.cells⟩
      · exact step_holds ready layout held h
  · exact step_holds ready layout held h

/-- A successful shift describes the machine step. -/
theorem shiftStep_holds {op : Wide.Extra} (held : s.Holds t A shapes u)
    (h : shiftStep t op width s = .ok s') :
    Wide.Allowed p u.regs op ∧ s'.Holds t A shapes (Wide.execute op width u) := by
  have count {b n : Nat} (eq : number (s.reg b) = some n) :
      ((Btcd.RiscV.reg u.regs b) &&& 31).toNat = n % 32 := by
    obtain ⟨at_, lt⟩ := number_holds eq (held.regs b)
    rw [at_, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact Nat.and_two_pow_sub_one_eq_mod n 5
  cases op <;> try contradiction
  case sllw d a b =>
    unfold shiftStep at h
    dsimp only at h
    split at h
    · rename_i n eq
      have lt : n % 32 < 32 := Nat.mod_lt _ (by decide)
      refine ⟨trivial, write_holds held h fun w eq' =>
        Value.turn_holds eq' (held.regs a) fun _ => ?_⟩
      rw [left_mask _ lt, count eq]
      exact signed_word _
    · contradiction
  case srlw d a b =>
    unfold shiftStep at h
    dsimp only at h
    split at h
    · rename_i n eq
      have lt : n % 32 < 32 := Nat.mod_lt _ (by decide)
      refine ⟨trivial, write_holds held h fun w eq' =>
        Value.turn_holds eq' (held.regs a) fun _ => ?_⟩
      rw [right_mask _ lt, count eq]
      exact signed_word _
    · contradiction

/-- One instruction of the first machine. It has the left shift of a word too. -/
def baseStep (t : Table) (shapes : List Shape) (op : Instruction) (width : Nat) (s : Snapshot) :
    Result Snapshot := match op with
  | .sllw d a b => shiftStep t (.sllw d a b) width s
  | op => wideStep t shapes op width s

/-- A successful step describes the machine step. -/
theorem baseStep_holds (ready : t.Ready) (layout : Layout A p shapes)
    (held : s.Holds t A shapes u) (h : baseStep t shapes op width s = .ok s') :
    Allowed p u.regs op ∧ s'.Holds t A shapes (execute op width u) := by
  unfold baseStep at h
  split at h
  · exact ⟨trivial, (shiftStep_holds (p := p) held h).2⟩
  · exact wideStep_holds ready layout held h

end BtcLean.Impl.ISA.RV64.Reflect
