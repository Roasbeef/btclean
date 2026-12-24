import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.X86.GoLayout

/-!
  # The slices that FindAndDelete reads on x86-64

  The caller passes a script code of any contents and a pattern that is not
  empty. Both may be inputs of the caller or buffers of earlier routines.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- The script `code` lies at `src` in the memory `m`, and the pattern lies at
`pat`. -/
structure Given (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (src pat : Word)
    (code pattern : List UInt8) (cap : Nat) : Prop where
  /-- The script lies outside the stack area. -/
  source : Source p H a m src code.length
  /-- The bytes of the script. -/
  stored : Stored src code m
  /-- An offset in the script has 32 bits with a sign. -/
  bound : code.length < 2 ^ 31
  /-- The script fits in its slice. -/
  fits : code.length ≤ cap
  /-- The capacity of the slice is a signed integer. -/
  limit : cap < 2 ^ 63
  /-- The heap has room for a buffer as large as the script. -/
  room : H.charge code.length ≤ H.room m
  /-- The pattern lies outside the stack area. -/
  target : Source p H a m pat pattern.length
  /-- The bytes of the pattern. -/
  bytes : Stored pat pattern m
  /-- The length of the pattern is a signed integer. -/
  small : pattern.length < 2 ^ 63

end BtcLean.Impl.ISA.X86.Deletion
