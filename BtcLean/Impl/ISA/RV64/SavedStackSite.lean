import BtcLean.Impl.ISA.RV64.EngineStackCall
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The memory that btcd's DropN uses on RV64

  This record collects the access rights and the separation conditions for DropN
  and nipN. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The parts of memory that DropN and nipN use. -/
structure Site (p : Permissions) (w st main g : Word) (c : Nat) : Prop where
  /-- DropN is executable and no store changes it. -/
  drop : TextAccess p btcdRV64DropNBase btcdRV64DropN.size
  /-- The frames miss DropN. -/
  dropSafe : DisjointRead w 208 btcdRV64DropNBase btcdRV64DropN.size ∧
    DisjointRead (st + 8) 8 btcdRV64DropNBase btcdRV64DropN.size
  /-- nipN is executable. -/
  nip : TextAccess p btcdRV64NipNBase btcdRV64NipN.size
  /-- The frames miss nipN. -/
  nipSafe : DisjointRead w 208 btcdRV64NipNBase btcdRV64NipN.size ∧
    DisjointRead (st + 8) 8 btcdRV64NipNBase btcdRV64NipN.size
  /-- The frames can be written. -/
  write : Span p.writable w 208
  /-- The frames can be read. -/
  read : Span p.readable w 208
  /-- The stack pointer is aligned. -/
  aligned : w.toNat % 8 = 0
  /-- The stack guard. -/
  guard : DataAccess p.readable (g + 16) 8 ∧ DisjointRead w 208 (g + 16) 8 ∧
    DisjointRead (st + 8) 8 (g + 16) 8
  /-- The stack object. -/
  record : Span p.readable st 24 ∧ st.toNat % 8 = 0 ∧ DataAccess p.writable (st + 8) 8
  /-- The stack object lies outside the frames. -/
  apart : DisjointRead w 208 st 24
  /-- The array of headers. -/
  array : Span p.readable main (24 * c) ∧ main.toNat % 8 = 0
  /-- The array lies outside the frames. -/
  arrayApart : DisjointRead w 208 main (24 * c)

end BtcLean.Impl.ISA.RV64.SavedStack
