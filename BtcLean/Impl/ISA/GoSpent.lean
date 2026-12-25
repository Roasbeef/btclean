import BtcLean.Impl.ISA.GoOwned

/-!
  # What a stretch of a routine may change

  Between two points of a routine the memory changes in a few known ranges,
  in the unused stack below the frame and in the runtime's records. This is
  the memory part of `GoEffect`, without the runtime's assertion cache, so that
  every callee gives it.

  Checked claims:
  * Costs and ranges of consecutive stretches add up.
  * Safe ranges outside the listed ones keep their values.
  * The frame of the routine and its objects survive.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The change between two memories, as seen from the stack pointer `sp`. -/
structure GoSpent (H : GoHeap) (sp : Word) (rs : List (Word × Nat)) (cost : Nat)
    (m heap : Memory) : Prop where
  /-- Bytes in use stay in use, and at most the cost was taken. -/
  grown : H.Grown cost m heap
  /-- Safe bytes outside the ranges keep their values. -/
  kept : ∀ x, H.Safe sp m x → Outside rs x → heap x = m x

namespace GoSpent

variable {p : Permissions} {H : GoHeap} {a : StackArea} {sp g b o x : Word}
  {I : Word → Prop} {rs qs : List (Word × Nat)} {cost more n k d top : Nat}
  {start m heap out : Memory}

/-- Nothing happens without a step. -/
theorem refl : GoSpent H sp rs 0 m m := ⟨.refl, fun _ _ _ => rfl⟩

/-- Two stretches in a row. -/
theorem trans (h : GoSpent H sp rs cost m heap) (l : GoSpent H sp rs more heap out) :
    GoSpent H sp rs (cost + more) m out where
  grown := h.grown.trans l.grown
  kept x safe off := (l.kept x (safe.grown h.grown) off).trans (h.kept x safe off)

/-- More ranges and a higher cost weaken the statement. -/
theorem wider (h : GoSpent H sp rs cost m heap) (sub : ∀ r ∈ rs, r ∈ qs) (le : cost ≤ more) :
    GoSpent H sp qs more m heap where
  grown := ⟨h.grown.live, by have := h.grown.room; omega⟩
  kept x safe off := h.kept x safe fun r mem => off r (sub r mem)

/-- A stretch without library calls. The bytes that change are neither records
nor safe bytes outside the ranges. -/
theorem plain (same : ∀ x, H.records x → heap x = m x)
    (kept : ∀ x, H.Safe sp m x → Outside rs x → heap x = m x) : GoSpent H sp rs 0 m heap :=
  ⟨.plain same, kept⟩

/-- A read of safe bytes outside the ranges. -/
theorem read (h : GoSpent H sp rs cost m heap) (safe : Span (H.Safe sp m) b n)
    (clear : Clear rs b n) : readLE heap b n = readLE m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := safe.1; omega, fun i hi => safe.2 i (by omega)⟩
      fun r mem i hi => clear r mem i (by omega)]
    exact congrArg (fun b' : BitVec 8 => readLE m b n ||| (b'.zeroExtend 64 <<< (8 * n)))
      (h.kept _ (safe.2 n (Nat.lt_succ_self n)) fun r mem => clear r mem n (Nat.lt_succ_self n))

/-- The frame of the routine survives if the ranges hold no input. -/
theorem frame (h : GoSpent H a.sp rs cost m heap) (f : GoFrame p H a g I start m)
    (spare : ∀ x, I x → Outside rs x) : GoFrame p H a g I start heap :=
  { f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown h.grown⟩,
      fun x low high => h.grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (h.kept x (f.safe x mem) (spare x mem)).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown h.grown }

/-- An object of the routine stays one. -/
theorem owned (h : GoSpent H sp rs cost m heap) (own : GoOwned p H a I o n m) :
    GoOwned p H a I o n heap :=
  { own with safe := own.safe.mono fun _ s => s.grown h.grown }

/-- A write to an object of the routine. -/
theorem store (own : GoOwned p H a I o n m) (mem : (o, n) ∈ rs)
    (writes : Changes [(o, n)] m heap) : GoSpent H a.sp rs 0 m heap := by
  refine plain (fun x mine => writes x fun r one => ?_) fun x _ off => writes x fun r one => ?_
  · obtain rfl := List.mem_singleton.mp one
    dsimp only
    by_contra! inside
    have bad := (own.safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  obtain rfl := List.mem_singleton.mp one
  exact off _ mem

/-- Writes to the frame and to the argument slots. -/
theorem slots (f : GoFrame p H a g I start m) (writes : Changes [(a.sp + word k, n)] m heap)
    (fits : k + n ≤ a.top) (mem : (a.sp + word k, n) ∈ rs) : GoSpent H a.sp rs 0 m heap := by
  refine plain (fun x mine => writes x fun r one => ?_) fun x _ off => writes x fun r one => ?_
  · obtain rfl := List.mem_singleton.mp one
    exact f.held.off_high (f.held.records x mine) fits
  obtain rfl := List.mem_singleton.mp one
  exact off _ mem

/-- Writes to the unused stack below the frame. -/
theorem below (f : GoFrame p H a g I start m) (writes : Changes [(a.sp - word k, n)] m heap)
    (deep : k ≤ a.depth) (fits : n ≤ k) : GoSpent H a.sp rs 0 m heap := by
  have floor := f.held.deep
  refine plain (fun x mine => writes x fun r one => ?_) fun x safe _ => writes x fun r one => ?_
  · obtain rfl := List.mem_singleton.mp one
    exact f.held.off_low (f.held.records x mine) deep (by omega)
  obtain rfl := List.mem_singleton.mp one
  have bound := a.sp.isLt
  have place := x.isLt
  dsimp only
  rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
  rcases safe.high with low | high <;> omega

/-- Writes below the frame and to ranges that hold no record. -/
theorem changed (f : GoFrame p H a g I start m) (writes : Changes ((a.sp - word k, n) :: rs) m heap)
    (deep : k ≤ a.depth) (fits : n ≤ k) (free : ∀ x, H.records x → Outside rs x) :
    GoSpent H a.sp rs 0 m heap := by
  have floor := f.held.deep
  refine plain (fun x mine => writes x fun r one => ?_) fun x safe off => writes x fun r one => ?_
  · rcases List.mem_cons.mp one with rfl | other
    · exact f.held.off_low (f.held.records x mine) deep (by omega)
    exact free x mine r other
  rcases List.mem_cons.mp one with rfl | other
  · have bound := a.sp.isLt
    have place := x.isLt
    dsimp only
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
    rcases safe.high with low | high <;> omega
  exact off r other

/-- A step of a callee that keeps the caller's link. The callee's argument
slots end below the offset `top`. -/
theorem step (f : GoFrame p H a g I start m)
    (step : StackArea.Step H (a.callee k d n) cost m heap) (deep : k + d ≤ a.depth)
    (some : k ≤ a.depth) (fits : n ≤ k + (8 + top)) (mem : (a.sp + word 8, top) ∈ rs)
    (link : ∀ i < 8, heap (a.sp + word i) = m (a.sp + word i)) :
    GoSpent H a.sp rs cost m heap := by
  refine ⟨step.grown, fun x safe off => ?_⟩
  have floor := f.held.deep
  have bound := a.sp.isLt
  have place := x.isLt
  by_cases own : (x - a.sp).toNat < 8
  · have same := link _ own
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at same
  refine step.kept x (f.held.safe safe some) ?_
  have far := off _ mem
  dsimp only at far
  change d + n ≤ (x - (a.sp - word k - word d)).toNat
  rw [BitVec.sub_sub, word, word, ← BitVec.ofNat_add, ← word, BitVec.toNat_sub,
    StackArea.below_nat (by omega)]
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at far
  rw [BitVec.toNat_sub] at own
  rcases safe.high with low | high <;> omega

end GoSpent

end BtcLean.Impl.ISA
