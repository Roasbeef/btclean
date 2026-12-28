import BtcLean.Impl.ISA.X86.Chain.Go.SliceCopy
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # The copy of a slice in the simple program on x86-64

  Checked claims:
  * `sliceCopy`: the simple library meets the contract of `typedslicecopy`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `typedslicecopy` copies the elements of the slice at RDI to RBX. The first
word of the type at RAX is the size of one of them. -/
def copySlice (s : State) : State :=
  back s s.regs fun x =>
    if (x - s.regs 3).toNat < (readLE s.mem (s.regs 0) 8).toNat * (s.regs 6).toNat then
      s.mem (s.regs 7 + (x - s.regs 3))
    else s.mem x

variable {serve : Word → State → State}

/-- The simple library copies slices. -/
theorem sliceCopy (at_ : serve 0x486f40#64 = copySlice) : SliceCopy (program serve) := by
  intro S r f m fs e n room ready type size _ count few small total _ _
  have width : (readLE m (r 0) 8).toNat = e ∨ n = 0 := by
    by_cases none : n = 0
    · exact .inr none
    have : e ≤ e * n := Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero none)
    rw [read_agree (a := r 0) (n := 8) fun x hit =>
      ready.world.still x (type x (lt_of_lt_of_le hit (show 8 ≤ 48 by decide))), size,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .inl rfl
  have eq : (readLE m (r 0) 8).toNat * (r 6).toNat = e * n := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases width with eq | rfl
    · rw [eq]
    · rfl
  refine leads_back at_ rfl ready (grows_stores (serve := serve) (S := S) (w := [(r 3, e * n)])
    (fun x off => ?_) (fun s mem => ready.able s (.tail _ mem)) fun s mem => .tail _ mem)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ fun i lt => ?_
  · refine ite_eq_right ?_
    dsimp only
    rw [eq]
    exact outside_iff.mp off _ (.head _)
  · have at_ : r 3 + BitVec.ofNat 64 i - r 3 = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [at_, eq]
    rw [ite_eq_left (by rw [BitVec.toNat_ofNat]; omega)]

end BtcLean.Impl.ISA.X86.Chain.Model
