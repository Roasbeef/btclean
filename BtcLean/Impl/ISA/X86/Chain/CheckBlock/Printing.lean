import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Stage

/-!
  # The type `Printing`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later Text Texts)
open Wide

/-- The function builds its message. The strings `ts` exist and have cost `c` requests. -/
structure Printing (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (ts : List Text) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The registers. -/
  regs : Regs r u
  /-- The text of the hash. -/
  u13 : u 13 = r 4 - 232#64
  /-- The copy of the message of the transaction. -/
  u15 : u 15 = r 4 - 200#64
  /-- The address of the message of the transaction. -/
  spot : readLE heap (r 4 - 328#64) 8 = r 4 - 96#64
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState (user p) H (r 6) heap
  /-- The strings. -/
  strings : Texts (user p) H (ranges r) c ts m heap

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
