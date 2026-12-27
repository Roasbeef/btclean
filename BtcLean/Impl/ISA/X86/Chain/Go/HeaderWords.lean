import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt

/-!
  # A block header that btcd builds on x86-64

  A header that a function has just built lies in memory of the run, not in the inputs.

  Checked claims: none. This module defines when the memory holds a header.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (epoch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Consensus

/-- The structure at `a` holds the header `h`. Its time is in the local time zone. -/
structure HeaderWords (m : Memory) (a : Word) (h : BlockHeader) : Prop where
  /-- The version. -/
  version : readLE m a 4 = BitVec.ofNat 64 h.version.toNat
  /-- The hash of the previous block. -/
  previous : Symbolic.Bytes m (a + 4#64) h.prevBlockHash.bytes
  /-- The merkle root. -/
  root : Symbolic.Bytes m (a + 36#64) h.merkleRoot.bytes
  /-- The time has no nanoseconds. -/
  nanos : readLE m (a + 72#64) 8 = 0#64
  /-- The seconds of the time. -/
  time : readLE m (a + 80#64) 8 = BitVec.ofNat 64 (h.time.toNat + epoch)
  /-- The time zone. -/
  zone : readLE m (a + 88#64) 8 = localZone
  /-- The compact target. -/
  bits : readLE m (a + 96#64) 4 = BitVec.ofNat 64 h.bits.toNat
  /-- The nonce. -/
  nonce : readLE m (a + 100#64) 4 = BitVec.ofNat 64 h.nonce.toNat

end BtcLean.Impl.ISA.X86.Go
