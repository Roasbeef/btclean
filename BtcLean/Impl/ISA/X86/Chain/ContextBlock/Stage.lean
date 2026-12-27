import BtcLean.Impl.ISA.RV64.Chain.StateInvalid
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Regs
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved

/-!
  # The type `Stage`

  This type belongs to `Frame.lean`:
  the frame of ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later Since)
open Wide

/-- The ranges that change before the witness check. -/
abbrev ranges (r : Nat → Word) : List (Word × Nat) :=
  [(r 6, 72), (r 4 - 17544#64, 17544)]

/-- What holds at every place of the function until the witness check. RBX holds `n`. The
changes cost `c` requests. -/
structure Stage (p : Permissions) (H : Heap (UserData p)) (fs n : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The registers. -/
  regs : Regs n r u
  /-- The entry of the previous block is on the stack. -/
  index : readLE heap (r 4 - 800#64) 8 = r 1
  /-- So is the manager. -/
  manager : readLE heap (r 4 - 792#64) 8 = r 2
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState (user p) H (r 6) heap

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
