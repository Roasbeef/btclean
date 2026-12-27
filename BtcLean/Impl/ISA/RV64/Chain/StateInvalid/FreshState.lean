import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `FreshState`

  This type belongs to `StateInvalid.lean`:
  recording a rejection in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The state object at `a` has no verdict yet and two empty texts. -/
structure FreshState (p : Permissions) (H : Heap (Data p)) (a : Word) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 72)
  /-- It is in use. -/
  taken : H.Owned m a 72
  /-- The mode is valid. -/
  mode : readLE m a 4 = 0#64
  /-- The reason is empty. -/
  reason : readLE m (a + 8#64) 8 = a + 24#64
  /-- The message is empty. -/
  message : readLE m (a + 40#64) 8 = a + 56#64

end BtcLean.Impl.ISA.RV64.Chain
