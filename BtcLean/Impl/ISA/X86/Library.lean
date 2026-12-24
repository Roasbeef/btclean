import BtcLean.Impl.ISA.X86.Machine

/-!
  # Library calls outside the checked code

  The checked code calls functions whose own machine code is not part of
  a proof. A library gives the entry condition of such calls and relates
  each entry to the states that may come back.
-/

namespace BtcLean.Impl.ISA.X86

/-- The contract for calls that leave the checked code. -/
structure Library where
  /-- What the caller must establish at the entry. -/
  ready : State → Prop
  /-- The states that the service may return from that entry. -/
  reply : State → State → Prop

end BtcLean.Impl.ISA.X86
