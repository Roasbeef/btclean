import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.GoSpent

/-!
  # Changes of a frame as its caller sees them

  A routine states its changes for ranges of its own frame. Its caller lists
  larger ranges, and the frame itself is unused stack for the caller.

  Checked claims:
  * A change of a range is a change of every range that contains it.
  * A change that a callee makes in its frame is no change for the caller.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {sp g o : Word} {I : Word → Prop}
  {rs qs : List (Word × Nat)} {cost more k l n : Nat} {start m heap : Memory}

/-- Larger ranges weaken the statement. -/
theorem GoSpent.mono (h : GoSpent H sp rs cost m heap) (sub : ∀ r ∈ rs, ∃ q ∈ qs, Inside r q) :
    GoSpent H sp qs cost m heap where
  grown := h.grown
  kept x safe off := h.kept x safe fun r mem => by
    obtain ⟨q, one, inner⟩ := sub r mem
    exact inner.outside (off q one)

/-- A higher bound for the cost. -/
theorem GoSpent.weaken (h : GoSpent H sp rs cost m heap) (le : cost ≤ more) :
    GoSpent H sp rs more m heap := h.wider (fun _ mem => mem) le

/-- A write to a range of the frame costs nothing. -/
theorem GoFrame.spend (f : GoFrame p H a g I start m) (fits : l + n ≤ a.top)
    (writes : Changes [(a.sp + word l, n)] m heap) :
    GoSpent H a.sp [(a.sp + word l, n)] 0 m heap :=
  .slots f writes fits (.head _)

/-- A write to an object of the routine costs nothing. -/
theorem GoOwned.spend (own : GoOwned p H a I o n m) (writes : Changes [(o, n)] m heap) :
    GoSpent H a.sp [(o, n)] 0 m heap := .store own (.head _) writes

/-- The change that a callee makes in its own frame and in other ranges is a
change of the caller. -/
theorem GoFrame.rise (f : GoFrame p H a g I start m) (deep : k ≤ a.depth)
    (h : GoSpent H (a.sp - word k) rs cost m heap)
    (cover : ∀ r ∈ rs, Inside r (a.sp - word k, k) ∨ ∃ q ∈ qs, Inside r q) :
    GoSpent H a.sp qs cost m heap := by
  have low := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  refine ⟨h.grown, fun x safe off => h.kept x (f.held.safe safe deep) fun r mem => ?_⟩
  rcases cover r mem with below | ⟨q, one, inner⟩
  · refine below.outside ?_
    have place := x.isLt
    have bound := a.sp.isLt
    dsimp only
    rw [BitVec.toNat_sub, base]
    rcases safe.high with small | big <;> omega
  exact inner.outside (off q one)

/-- A slice keeps its bytes during steps that spare it. -/
theorem Source.still (s : Source p H a m o n) (e : GoSpent H a.sp rs cost m heap)
    (clear : Clear rs o n) : ∀ i, i < n → heap (o + word i) = m (o + word i) :=
  fun i hi => e.kept _ (s.2.1.2 i hi) fun r mem => clear r mem i hi

/-- Such a slice stays in use. -/
theorem Source.grown (s : Source p H a m o n) (e : H.Grown cost m heap) : Source p H a heap o n :=
  ⟨s.1, s.2.1.mono fun _ safe => safe.grown e, s.2.2⟩

end BtcLean.Impl.ISA
