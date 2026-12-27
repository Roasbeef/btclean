import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The memory that Core's block reader may use on x86-64

  Checked claims: none. This module has definitions only.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The ranges of the caller are in use when the block reader starts in the
memory `m`. -/
structure BlockOwns {p : Permissions} (H : Heap (UserData p)) (r : Nat → Word) (a b : Word)
    (size : Nat) (m : Memory) : Prop where
  /-- The stack. -/
  stack : H.Owned m (r 4 - 5112#64) 5120
  /-- The block. -/
  object : H.Owned m (r 6) 104
  /-- The stream. -/
  stream : H.Owned m a 32
  /-- Its bytes. -/
  bytes : H.Owned m b size

end BtcLean.Impl.ISA.X86.Parse
