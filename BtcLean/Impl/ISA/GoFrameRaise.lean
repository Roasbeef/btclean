import BtcLean.Impl.ISA.GoFrame

/-!
  # The stack area at a return on Go

  A callee returns, and the frame base of the caller is higher. The callee's
  frame is then free.

  Checked claims:
  * The facts of an area hold for the same bytes with a higher frame base.
-/

namespace BtcLean.Impl.ISA.GoFrame

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
  {m : Memory} {k : Nat}

private theorem place (f : GoFrame p H a g I m m) (fits : k < a.top) :
    (a.sp + word k).toNat = a.sp.toNat + k ∧
      a.sp + word k - word (a.depth + k) = a.sp - word a.depth := by
  have span := f.held.write.1
  have low := f.held.deep
  rw [StackArea.below_nat (by omega)] at span
  constructor
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  · rw [show word (a.depth + k) = word a.depth + word k from BitVec.ofNat_add _ _]
    generalize word a.depth = d
    generalize word k = l
    grind

/-- Same bytes, other base. -/
theorem raise_off (f : GoFrame p H a g I m m) (fits : k < a.top) {x : Word} :
    StackArea.Off ⟨a.sp + word k, a.depth + k, a.top - k⟩ x ↔ a.Off x := by
  unfold StackArea.Off
  dsimp only
  rw [(place f fits).2]
  omega

/-- A safe byte outside the area is safe from calls at the higher base. -/
theorem raise_safe (f : GoFrame p H a g I m m) (fits : k < a.top) {x : Word}
    (safe : H.Safe a.sp m x) (off : a.Off x) : H.Safe (a.sp + word k) m x := by
  refine ⟨safe.live, safe.user, safe.high.imp_right fun high => ?_⟩
  have low := f.held.off_base off (n := a.top) le_rfl
  rw [(place f fits).1]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr high)] at low
  omega

/-- The area with a frame base that is `k` bytes higher. -/
theorem upward (f : GoFrame p H a g I m m) (fits : k < a.top) (even : k % 8 = 0) :
    GoFrame p H ⟨a.sp + word k, a.depth + k, a.top - k⟩ g I m m := by
  obtain ⟨nat, same⟩ := place f fits
  have span := f.held.write.1
  have low := f.held.deep
  have sum : a.depth + k + (a.top - k) = a.depth + a.top := by omega
  have lined := f.aligned
  have bound := f.bound
  refine ⟨⟨?_, ?_, ?_, fun x mine => (raise_off f fits).mpr (f.held.records x mine)⟩, ?_, ⟨?_, ?_⟩,
    f.guard, ?_, f.mark, fun x mem => (raise_off f fits).mpr (f.off x mem), f.same,
    fun x mem => raise_safe f fits (f.safe x mem) (f.off x mem)⟩
  · change _ + (a.depth + k) ≤ (a.sp + word k).toNat
    omega
  · dsimp only
    rw [same, sum]
    exact f.held.write
  · dsimp only
    rw [same, sum]
    exact f.held.read
  · change (a.sp + word k).toNat % 8 = 0
    omega
  · have part := f.used.area.field k (a.top - k) (by omega)
    refine ⟨part.1, fun i hi => ?_⟩
    dsimp only at hi
    have at_ := part.2 i hi
    refine ⟨at_.live, at_.user, .inr ?_⟩
    dsimp only
    have one := part.1
    dsimp only [word] at one ⊢
    rw [BitVec.toNat_add (x := a.sp + BitVec.ofNat 64 k), BitVec.toNat_ofNat]
    have := (a.sp + BitVec.ofNat 64 k).isLt
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro x floor below
    dsimp only at below
    by_cases deep : x.toNat < a.sp.toNat
    · exact f.used.whole x floor deep
    have at_ := f.used.area.2 (x.toNat - a.sp.toNat) (by omega)
    have eq : a.sp + BitVec.ofNat 64 (x.toNat - a.sp.toNat) = x := by
      apply BitVec.eq_of_toNat_eq
      have := x.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.toNat - _) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [eq] at at_
    exact at_.live
  · change _ + (a.depth + k) ≤ (a.sp + word k).toNat
    omega

/-- Two consecutive runs of a routine. -/
theorem trans {start m heap : Memory} (f : GoFrame p H a g I start m)
    (next : GoFrame p H a g I m heap) : GoFrame p H a g I start heap :=
  { next with
    bound := f.bound
    mark := f.mark
    same := fun x mem => (next.same x mem).trans (f.same x mem) }

end BtcLean.Impl.ISA.GoFrame
