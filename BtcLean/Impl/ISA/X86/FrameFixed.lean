import BtcLean.Impl.ISA.X86.FrameShapeUsable

/-!
  # The record `FrameFixed`

  The facts that hold from the entry of a routine to its return. It may change
  its frame and the ranges `rest`.

  Checked claims: none. The module only states the type for `FrameState`.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The facts that hold from the entry of a routine to its return. It may
change its frame and the ranges `rest`. -/
structure FrameFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs : Word) (A : FrameShape) (sp : Word) (rest : List (Word × Nat)) :
    Prop where
  /-- The storage functions and the stack. -/
  ses : Session p H lib S base fs
  /-- The frame. -/
  frame : StackFrame S A.depth A.size sp
  /-- Its size. -/
  usable : A.Usable
  /-- The other ranges lie on the shared stack. -/
  inside : ∀ r ∈ rest, Part r S
  /-- They are not in the frame. -/
  apart : ∀ r ∈ rest, Apart (A.range sp) r

end BtcLean.Impl.ISA.X86
