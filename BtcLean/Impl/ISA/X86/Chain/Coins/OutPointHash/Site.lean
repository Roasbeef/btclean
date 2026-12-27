import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
# A call of the hash function for an outpoint on x86-64

The caller gives the two words of the key, the hash of a transaction and the number of an
output.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spells)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The outpoint is not part of the frame. -/
structure HashSite (p : Permissions) (r : Nat → Word) (o : OutPoint) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The frame. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The hash of the transaction. -/
  txid : Shown (reads p) 4 (r 2, 32)
  /-- Its bytes. -/
  bytes : Spells (r 2) o.txid.bytes m
  /-- The number of the output. -/
  vout : (r 1).setWidth 32 = o.vout.toBitVec
  /-- The hash lies outside the frame. -/
  apart : Apart (r 4 - 24#64, 24) (r 2, 32)

end BtcLean.Impl.ISA.X86.Chain
