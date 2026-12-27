import BtcLean.Impl.ISA.RV64.Chain.StringDispose
import BtcLean.Impl.ISA.RV64.Chain.StringOf
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `Recorded`

  This type belongs to `Reject.lean`:
  the calls of a reject path in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The state is rejected and the strings on the stack still exist. -/
structure Recorded (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (st code : Word)
    (c : Nat) (ts : List Text) (m1 m : Memory) : Prop where
  /-- The mode is invalid. -/
  mode : readLE m st 4 = 1#64
  /-- The result code. -/
  result : readLE m (st + 4#64) 4 = code
  /-- The strings of the state come first. -/
  texts : ∃ u v : Text, u.at_ = st + 8#64 ∧ v.at_ = st + 40#64 ∧ Texts p H R c (v :: u :: ts) m1 m

end BtcLean.Impl.ISA.RV64.Chain
