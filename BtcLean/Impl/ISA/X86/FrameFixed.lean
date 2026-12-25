import BtcLean.Impl.ISA.X86.CheckSigVectorStorage
import BtcLean.Impl.ISA.X86.FrameUsable

/-!
  # The setting of a routine on x86-64

  The proofs about one routine share the facts about its frame, the stack and
  the storage functions.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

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
