import BtcLean.Impl.ISA.RV64.Chain.InlineReason
import BtcLean.Impl.ISA.RV64.Chain.TxFrame
import BtcLean.Impl.ISA.RV64.Chain.TxReject.TxFault

/-!
  # The type `TxFaultKnown`

  This type belongs to `TxReject.lean`:
  the rejections of CheckTransaction in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The ranges of a rejection. -/
abbrev txDesk (c : TxFault) (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - c.slot, 32), (r 2 - 120#64, 32), below (r 2 - 272#64)]

/-- The state records the rejection and the strings of the function still exist. -/
structure TxFaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : TxFault) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers of the function. -/
  regs : TxRegs cell r u
  /-- The address of the short text of the message. -/
  u8 : u 8 = r 2 - 104#64
  /-- The address of the short text of the reason. -/
  mark : u c.mark = r 2 - c.slot + 16#64
  /-- The result false. -/
  u10 : u 10 = 0#64
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The strings of the state are short. -/
  short : ShortState (r 11) heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - c.slot ∧ y.at_ = r 2 - 120#64 ∧ y.blocks = [] ∧
    Recorded p H (txDesk c r) (r 11) 1#64 3 [y, x] m heap

end BtcLean.Impl.ISA.RV64.Chain
