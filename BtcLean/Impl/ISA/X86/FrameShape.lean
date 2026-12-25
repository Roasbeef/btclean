import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.X86.CheckSigVectorStorage

/-!
  # The record `FrameShape`

  How many bytes a routine uses below and above its stack pointer.

  Checked claims: none. The module only states the type for `FrameState`.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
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
def callSlots : List (Word × Nat) := [(18446744073709547512#64, 4096)]

end BtcLean.Impl.ISA.X86
