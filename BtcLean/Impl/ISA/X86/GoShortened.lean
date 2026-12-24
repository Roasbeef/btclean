import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The slice that a script routine returns on x86-64

  The routines that remove parts of a script return the script slice itself
  if there was nothing to remove. Otherwise they return a new buffer.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers `r` hold the slice of `result`, a shortened form of the
script `code` at `src`. A shorter result lies in a new buffer. -/
structure Shortened (p : Permissions) (H : GoHeap) (src : Word) (code result : List UInt8)
    (cap : Nat) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The length of the result. -/
  len : r 3 = word result.length
  /-- The bytes of the result. -/
  stored : Stored (r 0) result heap
  /-- The result is the script slice or a new buffer. -/
  place : (result = code ∧ r 0 = src ∧ r 1 = word cap) ∨
    ∃ size, result.length ≤ size ∧ size ≤ code.length ∧ 0 < size ∧ r 1 = word size ∧
      New p H (r 0) size m heap

end BtcLean.Impl.ISA.X86
