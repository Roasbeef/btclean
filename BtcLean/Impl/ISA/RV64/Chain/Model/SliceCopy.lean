import BtcLean.Impl.ISA.RV64.Chain.Go.SliceCopy
import BtcLean.Impl.ISA.RV64.Chain.Model.Grows

/-!
  # The copy of a slice in the simple program

  Checked claims:
  * `sliceCopy`: the simple library meets the contract of `typedslicecopy`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `typedslicecopy` copies the elements of the slice at X13 to X11. The first
word of the type at X10 is the size of one of them. -/
def copySlice (s : State) : State :=
  ⟨s.regs 1, s.regs, fun x =>
    if (x - s.regs 11).toNat < (readLE s.mem (s.regs 10) 8).toNat * (s.regs 14).toNat then
      s.mem (s.regs 13 + (x - s.regs 11))
    else s.mem x⟩

variable {serve : Word → State → State}

/-- The simple library copies slices. -/
theorem sliceCopy (at_ : serve 0x7ad80#64 = copySlice) : SliceCopy (program serve) := by
  intro S r m e n room ready type size _ count few small total _ _
  have width : (readLE m (r 10) 8).toNat = e ∨ n = 0 := by
    by_cases none : n = 0
    · exact .inr none
    have : e ≤ e * n := Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero none)
    rw [read_agree (a := r 10) (n := 8) fun x hit =>
      ready.world.still x (type x (lt_of_lt_of_le hit (show 8 ≤ 48 by decide))), size,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .inl rfl
  have eq : (readLE m (r 10) 8).toNat * (r 14).toNat = e * n := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases width with eq | rfl
    · rw [eq]
    · rfl
  have grows : Grows (r 2) [(r 2 + 8#64, 40), (r 11, e * n)] 0 m
      (copySlice ⟨0x7ad80#64, r, m⟩).mem := by
    refine .stores (serve := serve) (S := S) (w := [(r 11, e * n)]) (fun x off => ?_)
      (fun s mem => ready.able s (.tail _ mem)) fun s mem => .tail _ mem
    refine ite_eq_right ?_
    dsimp only
    rw [eq]
    exact outside_iff.mp off _ (.head _)
  refine leads_serve at_ grows.frozen (grows.returned rfl rfl fun i lt => ?_)
  have at_ : r 11 + BitVec.ofNat 64 i - r 11 = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [copySlice, at_, eq]
  rw [ite_eq_left (by rw [BitVec.toNat_ofNat]; omega)]

end BtcLean.Impl.ISA.RV64.Chain.Model
