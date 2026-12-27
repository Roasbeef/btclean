import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.LongSupplies
import BtcLean.Impl.ISA.RV64.LoopFreed

/-!
  # What Execute needs for a long witness on RV64

  This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)

/-- What Execute needs if the items of the witness may not fit in the table of the main stack. The
memory is `m`, and the slice of the witness is at `wit`. -/
structure LongCall (j : Job) (lib : Library) (w : Turn) (wit : Word) (items : List Item)
    (d rate : Nat) (m : Memory) : Prop where
  /-- The engine starts with room for 1,003 items. -/
  three : j.pl.rows = 1003
  /-- The runtime can move the table. -/
  supplies : LongSupplies j.p lib j.H j.need d rate items.length
  /-- The witness does not contain the header of the stack. -/
  witness : Witnessed j.p (headless j.pl.vm w.I) m wit items
  /-- The other premises do not depend on this header. -/
  freed : Freed j w

end BtcLean.Impl.ISA.RV64.Loop
