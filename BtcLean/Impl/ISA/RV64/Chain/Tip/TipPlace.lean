import BtcLean.Impl.ISA.RV64.Chain.Step.StepPlace

/-!
  # The objects of a change of the tip in Core
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses of the objects that `ConnectTip` and `DisconnectTip` use, and the hashes of the
blocks. -/
structure TipPlace extends StepPlace where
  /-- The logger. -/
  logger : Word
  /-- The queue of events for other parts of the program. -/
  signals : Word
  /-- The four words of the hash of an entry. -/
  hash : Word → Nat → Word

end BtcLean.Impl.ISA.RV64.Chain
