import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt

/-!
# The conditions of the hash of an outpoint

`SipHashUint256Extra` gets the key, the address of the hash of the transaction and the number of
the output.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The outpoint is not part of the frame. -/
structure HashSite (p : Permissions) (r : Nat → Word) (o : OutPoint) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame. -/
  stack : Owned p.readable p.writable 8 (r 2 - 96#64, 96)
  /-- The hash of the transaction. -/
  txid : Shown p.readable 1 (r 12, 32)
  /-- Its bytes. -/
  bytes : Spells (r 12) o.txid.bytes m
  /-- The number of the output. -/
  vout : r 13 = BitVec.signExtend 64 o.vout.toBitVec
  /-- The hash lies outside the frame. -/
  apart : Apart (r 2 - 96#64, 96) (r 12, 32)

end BtcLean.Impl.ISA.RV64.Chain
