import BtcLean.Impl.ISA.GoOwned

/-!
  # Steps that spare the inputs of a Go frame

  Checked claims:
  * The frame survives steps that spare its inputs and the records of the
    runtime. It also survives growth of the heap that spares the inputs.
  * The records of the runtime lie outside every object of the routine.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
  {m heap : Memory} {cost : Nat}

/-- Steps that spare the inputs and the runtime's records keep the frame. -/
theorem GoFrame.quiet {start : Memory} (f : GoFrame p H a g I start m)
    (records : ∀ x, H.records x → heap x = m x) (same : ∀ x, I x → heap x = m x) :
    GoFrame p H a g I start heap ∧ H.Grown 0 m heap := by
  have grown : H.Grown 0 m heap := .plain records
  exact ⟨{ f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (same x mem).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown grown }, grown⟩

/-- The runtime's records lie outside every object of the routine. -/
theorem GoOwned.records {o x : Word} {size : Nat}
    (own : GoOwned p H a I o size m) (mine : H.records x) : size ≤ (x - o).toNat := by
  by_contra! inside
  have bad := (own.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- A frame survives growth of the heap if the inputs do. -/
theorem GoFrame.lifted {a : StackArea} {start : Memory}
    (f : GoFrame p H a g I start m) (grown : H.Grown cost m heap)
    (same : ∀ x, I x → heap x = m x) : GoFrame p H a g I start heap :=
  { f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (same x mem).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown grown }

end BtcLean.Impl.ISA
