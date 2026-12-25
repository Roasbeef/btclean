import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.StackBlock

/-!
  # The frame of a routine on RV64

  A routine uses a range below its stack pointer for calls and a range above
  it for its variables.

  Checked claims:
  * Every slot that fits is part of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open StackBlock (spots)

/-- How many bytes a routine uses below and above its stack pointer. -/
structure FrameShape where
  /-- The bytes below, for calls. -/
  depth : Nat
  /-- The bytes above. -/
  size : Nat

/-- These slots lie in a frame of this shape. -/
abbrev FrameShape.Fits (A : FrameShape) (os : List (Word × Nat)) : Prop :=
  ∀ o ∈ os, (o.1 + BitVec.ofNat 64 A.depth).toNat + o.2 ≤ A.depth + A.size

/-- The whole frame. -/
def FrameShape.range (A : FrameShape) (sp : Word) : Word × Nat :=
  (sp - BitVec.ofNat 64 A.depth, A.depth + A.size)

/-- What storage calls use below the stack pointer. -/
def callSlots : List (Word × Nat) := [(18446744073709547520#64, 4096)]

variable {sp : Word} {os : List (Word × Nat)}

/-- Every slot is part of the frame. -/
theorem FrameShape.slots (A : FrameShape) (fit : A.Fits os) :
    ∀ q ∈ spots sp os, Part q (A.range sp) := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  have := Part.at_ (s := A.range sp) (o.1 + BitVec.ofNat 64 A.depth) o.2 (fit o own)
  rwa [FrameShape.range, BitVec.add_comm o.1, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this

end BtcLean.Impl.ISA.RV64.CoreSpend
