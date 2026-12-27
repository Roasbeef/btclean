import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Regs
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved

/-!
  # The type `Stage`

  This type belongs to `Frame.lean`:
  the frame of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later Since)
open Wide

/-- The ranges that change outside the final store. -/
abbrev ranges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2, 72), (r 4 - 16728#64, 16728)]

/-- What holds at every place of the function. The changes cost `c` requests. -/
structure Stage (p : Permissions) (H : Heap (UserData p)) (fs : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The registers. -/
  regs : Regs r u
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState (user p) H (r 2) heap

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
