import BtcLean.Impl.ISA.RV64.Parse.StreamAt

/-!
  # The ranges in use when Core's block reader starts on RV64

  Checked claims: none. This module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The ranges of the caller are in use when the block reader starts in the
memory `m`. -/
structure BlockOwns {p : Permissions} (H : Heap (Data p)) (r : Nat → Word) (a b : Word)
    (size : Nat) (m : Memory) : Prop where
  /-- The stack. -/
  stack : H.Owned m (r 2 - 5264#64) 5264
  /-- The block. -/
  object : H.Owned m (r 11) 104
  /-- The stream. -/
  stream : H.Owned m a 32
  /-- Its bytes. -/
  bytes : H.Owned m b size

end BtcLean.Impl.ISA.RV64.Parse
