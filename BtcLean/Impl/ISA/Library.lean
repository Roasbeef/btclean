/-!
  # Library calls outside the checked code

  The checked code calls functions whose own machine code is not part of
  a proof. A library gives the entry condition of such calls and relates
  each entry to the states that may come back. The state type is that of
  either machine.
-/

namespace BtcLean.Impl.ISA

/-- The contract for calls that leave the checked code. -/
structure Library (σ : Type) where
  /-- What the caller must establish at the entry. -/
  ready : σ → Prop
  /-- The states that the service may return from that entry. -/
  reply : σ → σ → Prop

end BtcLean.Impl.ISA
