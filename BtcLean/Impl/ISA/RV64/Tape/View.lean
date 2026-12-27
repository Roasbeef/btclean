import BtcLean.Impl.ISA.RV64.Tape.Registers
import BtcLean.Impl.ISA.Tape.Storage

/-!
  # Symbolic state of the RV64 machine for 64-bit arithmetic

  Checked claims:
  * A state that fits a description fits every weaker one.
  * After an instruction that writes one register, the state fits the changed description.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Reflect (nth update nth_update Shape)
open BtcLean.Impl.ISA.Tape

namespace View

/-- The contents of a register. Register 0 is always zero. -/
def reg (s : View) (i : Nat) : Content := match i with
  | 0 => .addr 0 0
  | i + 1 => nth .top (i + 1) s.regs

/-- Move to the instruction after `width` bytes and write a register. -/
def put (s : View) (width i : Nat) (v : Content) : View := match i with
  | 0 => ⟨s.pc + width, s.regs, s.slots⟩
  | i + 1 => ⟨s.pc + width, update v (i + 1) s.regs, s.slots⟩

/-- The machine state fits the description. -/
structure Holds (W : World) (t : Log) (shapes : List Shape) (u : State) (s : View) : Prop where
  /-- The program counters agree. -/
  pc : u.pc = BitVec.ofNat 64 s.pc
  /-- Every register fits. -/
  regs : ∀ i, (s.reg i).Holds W t (Btcd.RiscV.reg u.regs i)
  /-- Every memory range fits. -/
  slots : s.slots.Holds W t shapes u.mem

variable {W : World} {t t' : Log} {shapes : List Shape} {s : View} {v : Content} {x : Word}
  {u : State}

/-- The description fits in a longer log. -/
theorem Holds.later (h : s.Holds W t shapes u) (more : t.Extends W.calls W.inputs t') :
    s.Holds W t' shapes u := ⟨h.pc, fun i => (h.regs i).later more, h.slots.later more⟩

/-- A write to a register changes its description alone. -/
theorem put_regs {r : Nat → Word} (held : ∀ i, (s.reg i).Holds W t (Btcd.RiscV.reg r i))
    (new : v.Holds W t x) (width d i : Nat) :
    ((s.put width d v).reg i).Holds W t (Btcd.RiscV.reg (Btcd.RiscV.put r d x) i) := by
  cases d with
  | zero => exact held i
  | succ d =>
    cases i with
    | zero => exact held 0
    | succ i =>
      change (nth .top (i + 1) (update v (d + 1) s.regs)).Holds W t
        (Btcd.RiscV.put r (d + 1) x (i + 1))
      rw [Btcd.RiscV.put_apply, ite_eq_right (Nat.succ_ne_zero d)]
      rcases nth_update .top v (i + 1) (d + 1) s.regs with ⟨eq, ne⟩ | ⟨eq, new' | top⟩
      · rw [eq, ite_eq_right ne]
        exact held (i + 1)
      · rw [new', ite_eq_left eq]
        exact new
      · rw [top]
        trivial

/-- The state after an instruction that writes one register. -/
theorem put_holds (held : s.Holds W t shapes u) (new : v.Holds W t x) (width d : Nat) :
    (s.put width d v).Holds W t shapes
      ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d x, u.mem⟩ where
  pc := by cases d <;> simp [put, held.pc, BitVec.ofNat_add]
  regs := put_regs held.regs new width d
  slots := by cases d <;> exact held.slots

/-- The second description follows from the first, except for the program counter. -/
def fitsData (s s' : View) : Bool :=
  (List.range 32).all (fun i => (s.reg i).fits (s'.reg i)) && s'.regs.length.beq 32 &&
    s.slots.fits s'.slots

/-- The second description follows from the first. -/
def fits (s s' : View) : Bool := s.pc.beq s'.pc && s.fitsData s'

private theorem nth_outside : ∀ (l : List Content) (i : Nat), l.length ≤ i → nth .top i l = .top
  | [], i, _ => by cases i <;> rfl
  | _ :: rest, i + 1, h => nth_outside rest i (by simpa using h)

/-- A weaker description fits the same state. -/
theorem fits_holds {s' : View} (h : s.fits s' = true) (held : s.Holds W t shapes u) :
    s'.Holds W t shapes u := by
  rw [fits, fitsData, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    List.all_eq_true] at h
  refine ⟨by rw [held.pc, Nat.eq_of_beq_eq_true h.1], fun i => ?_,
    Slots.fits_holds h.2.2 held.slots⟩
  by_cases lt : i < 32
  · exact Content.fits_holds (h.2.1.1 i (List.mem_range.mpr lt)) (held.regs i)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    change (nth .top (i + 1) s'.regs).Holds _ _ _
    rw [nth_outside _ _ (by rw [Nat.eq_of_beq_eq_true h.2.1.2]; omega)]
    trivial

end View

end BtcLean.Impl.ISA.RV64.Tape
