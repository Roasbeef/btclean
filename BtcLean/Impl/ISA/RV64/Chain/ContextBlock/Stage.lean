import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Stage
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Regs
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Saved

/-!
  # A stage of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The ranges that change before the witness check. -/
abbrev ranges (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 17488#64, 17488)]

/-- What holds at every place of the function until the witness check. Register 8
holds `n`. The changes cost `c` requests. -/
structure Stage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell n : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : Regs cell n r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
