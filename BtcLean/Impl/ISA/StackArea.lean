import BtcLean.Impl.ISA.GoHeap

/-!
  # The stack area around the base of a frame

  A routine owns its frame, and its callees use the stack below it. The area
  covers both. Its three numbers are the base of the frame, the depth below
  the base and the size above it.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A stack area around the base of a frame. -/
structure StackArea where
  /-- The base of the frame. -/
  sp : Word
  /-- The number of bytes below the base that callees may use. -/
  depth : Nat
  /-- The number of bytes from the base that the routine may use. This covers
  the frame and the argument slots. -/
  top : Nat

namespace StackArea

/-- A byte outside the area. -/
def Off (a : StackArea) (x : Word) : Prop :=
  a.depth + a.top ≤ (x - (a.sp - word a.depth)).toNat

/-- The area of a callee whose frame base lies `k` bytes lower. -/
def callee (a : StackArea) (k depth top : Nat) : StackArea := ⟨a.sp - word k, depth, top⟩

end StackArea

end BtcLean.Impl.ISA
