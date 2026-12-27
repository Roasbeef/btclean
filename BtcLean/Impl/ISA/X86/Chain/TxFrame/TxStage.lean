import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved
import BtcLean.Impl.ISA.X86.Chain.TxFrame.TxRegs

/-!
  # The type `TxStage`

  This type belongs to `TxFrame.lean`:
  the frame of CheckTransaction in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Since)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What holds at every place of the function. The changes of the frame cost `c` requests. -/
structure TxStage (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The registers. -/
  regs : TxRegs r u
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the stack and new blocks have changed. -/
  step : Since H [] [(r 4 - 4824#64, 4824)] c m heap

end BtcLean.Impl.ISA.X86.Chain
