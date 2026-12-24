import BtcLean.Impl.ISA.GoFrame

/-!
  # A callee that reads the frame of its caller

  A Go routine can build a closure in its own frame and pass its address to a
  callee. The callee reads the closure, so the closure counts as an input of
  the call.

  Checked claims:
  * The closure lies above the area of the callee, and no runtime call of the
    callee changes it.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The address lies in the range of `n` bytes at `b`. -/
def Near (b : Word) (n : Nat) (x : Word) : Prop := (x - b).toNat < n

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
  {start m : Memory} {k d top off n : Nat}

/-- The range contains its own addresses. -/
theorem Near.span {P : Word → Prop} {b : Word} (h : Span P b n) : Span (Near b n) b n := by
  refine ⟨h.1, fun j hj => ?_⟩
  unfold Near
  rw [BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj

/-- The frame of a callee that also reads `n` bytes at offset `off` of the
frame of its caller. -/
theorem GoFrame.nest (f : GoFrame p H a g I start m) (off n : Nat) (deep : k + d ≤ a.depth)
    (below : top ≤ k + off) (inside : off + n ≤ a.top) (even : k % 8 = 0) :
    GoFrame p H ⟨a.sp - word k, d, top⟩ g (fun x => I x ∨ Near (a.sp + word off) n x) m m := by
  have low := f.held.deep
  have high := (f.held.base f.held.write).1
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  refine (f.callee deep (top := top) (by omega) even).rebase.protect (fun x near => ?_)
    fun x near => ?_
  · unfold Near at near
    have num : (a.sp + word off).toNat = a.sp.toNat + off := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    change d + top ≤ (x - (a.sp - word k - word d)).toNat
    have lx := x.isLt
    have bottom : (a.sp - word k - word d).toNat = a.sp.toNat - k - d := by
      rw [StackArea.below_nat (by omega), base]
    rw [BitVec.toNat_sub, num] at near
    rw [BitVec.toNat_sub, bottom]
    omega
  have safe := (f.slot (off := off) (k := n) inside).2 _ near
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at safe
  exact f.held.safe safe (by omega)

end BtcLean.Impl.ISA
