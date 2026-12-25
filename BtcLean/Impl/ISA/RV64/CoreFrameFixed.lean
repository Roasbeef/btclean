import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.RV64.CoreFrameShape
import BtcLean.Impl.ISA.RV64.CoreGrantStorage
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # What holds during a whole routine on RV64

  From its entry to its return a routine keeps the shared stack, the frame
  and the ranges of its caller that it may change.

  Checked claims:
  * The frame can be read and written, and it lies on the shared stack.
  * Every range that the routine stores to is its own.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open StackBlock (spots)

/-- The facts that hold from the entry of a routine to its return. It may
change its frame and the ranges `rest`. -/
structure FrameFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell : Word) (A : FrameShape) (sp : Word) (rest : List (Word × Nat)) :
    Prop where
  /-- The storage functions and the stack. -/
  ses : Session p H lib S base cell
  /-- The frame. -/
  frame : StackFrame S A.depth A.size sp
  /-- There is room for storage calls. -/
  calls : A.Fits callSlots
  /-- The other ranges lie on the shared stack. -/
  inside : ∀ r ∈ rest, Part r S
  /-- They are not in the frame. -/
  apart : ∀ r ∈ rest, Apart (A.range sp) r

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell sp : Word} {A : FrameShape} {rest mine blocks rs os : List (Word × Nat)}

/-- The slots lie on the shared stack. -/
theorem FrameFixed.stacked (fixed : FrameFixed p H lib S base cell A sp rest) (fit : A.Fits os) :
    ∀ q ∈ spots sp os, Part q S :=
  fixed.frame.slots fit

/-- Every slot can be read and written. -/
theorem FrameFixed.room (fixed : FrameFixed p H lib S base cell A sp rest) :
    Room p A.depth A.size 0 sp := fixed.frame.room fixed.ses

/-- Every range that the routine may store to is its own. -/
theorem FrameFixed.within (fixed : FrameFixed p H lib S base cell A sp rest)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q) (fit : A.Fits os) :
    ∀ r ∈ rs ++ spots sp os, ∃ q ∈ S :: (blocks ++ mine), Part r q := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q, mem, part⟩ := own r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨S, List.mem_cons_self, part.trans (fixed.inside q mem)⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
  · exact ⟨S, List.mem_cons_self, fixed.stacked fit r mem⟩

/-- The space below the frame may be changed. -/
theorem FrameFixed.scratch (fixed : FrameFixed p H lib S base cell A sp rest) :
    ∃ r ∈ A.range sp :: rest, Part (callRange sp) r :=
  ⟨A.range sp, List.mem_cons_self, A.slots fixed.calls _ (by simp [spots, callSlots,
    callRange])⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
