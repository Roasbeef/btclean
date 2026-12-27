import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Stage
import BtcLean.Impl.ISA.X86.Chain.Reject

/-!
  # The type `Dropping`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Text)
open Wide

/-- The block is rejected. The strings `ts` of the function still exist. -/
structure Dropping (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (ts : List Text) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 344#64
  /-- The result false. -/
  u0 : u 0 = 0#64
  /-- The reason. -/
  u12 : u 12 = r 4 - 264#64
  /-- The message. -/
  u3 : u 3 = r 4 - 168#64
  /-- The text of the hash. -/
  u13 : u 13 = r 4 - 232#64
  /-- The copy of the message of the transaction. -/
  u15 : u 15 = r 4 - 200#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The address of the message of the transaction. -/
  spot : readLE heap (r 4 - 328#64) 8 = r 4 - 96#64
  /-- The address of the reason of the transaction. -/
  spot' : readLE heap (r 4 - 344#64) 8 = r 4 - 128#64
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- The state and the strings. -/
  record : Settled H (ranges r) (r 6) 1#64 c ts m heap

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
