import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `RejectedState`

  This type belongs to `StateInvalid.lean`:
  recording a rejection in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The state object at `a` has the mode invalid and the result code `code`. -/
structure RejectedState (p : Permissions) (H : Heap (Data p)) (a code : Word) (m0 m : Memory) :
    Prop where
  /-- The mode is invalid. -/
  mode : readLE m a 4 = 1#64
  /-- The result code. -/
  result : readLE m (a + 4#64) 4 = code
  /-- The reason and the message are strings. Their blocks were not in use in
  the memory `m0`. -/
  texts : ∃ n k bs cs, StringAt p H (a + 8#64) n bs m ∧ StringAt p H (a + 40#64) k cs m ∧
    (∀ q ∈ bs, Unused H m0 q) ∧ (∀ q ∈ cs, Unused H m0 q) ∧ ∀ q ∈ cs, ∀ r ∈ bs, Apart q r

end BtcLean.Impl.ISA.RV64.Chain
