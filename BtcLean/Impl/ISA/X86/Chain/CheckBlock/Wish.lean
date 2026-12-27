import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The type `Wish`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The two requests of the caller are in the low bytes of registers. -/
structure Wish (r u : Nat → Word) : Prop where
  /-- The wish for the proof of work. -/
  u12 : (u 12).setWidth 8 = (r 1).setWidth 8
  /-- The wish for the merkle root. -/
  u13 : (u 13).setWidth 8 = (r 8).setWidth 8

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
