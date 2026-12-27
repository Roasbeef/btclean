import BtcLean.Block.BlockHeader
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # A block header of btcd in memory

  The layout is the same as on RV64. Only the address of the local time zone
  and the permissions differ.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text epoch)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the local time zone. -/
abbrev localZone : Word := 0xfb3c00#64

/-- The structure at `a` is this header. -/
structure HeaderAt (G : Program) (S : Given) (a : Word) (h : BlockHeader) : Prop where
  /-- The structure can be read. -/
  shown : Shown (reads G.p) 8 (a, 104)
  /-- No function changes it. -/
  own : Within S.I (a, 104)
  /-- The version. -/
  version : readLE S.start a 4 = BitVec.ofNat 64 h.version.toNat
  /-- The hash of the previous block. -/
  previous : Text G.base S (a + 4#64) h.prevBlockHash.bytes
  /-- The merkle root. -/
  root : Text G.base S (a + 36#64) h.merkleRoot.bytes
  /-- The time has no nanoseconds. -/
  nanos : readLE S.start (a + 72#64) 8 = 0#64
  /-- The seconds of the time. -/
  time : readLE S.start (a + 80#64) 8 = BitVec.ofNat 64 (h.time.toNat + epoch)
  /-- The time zone is UTC or the local one. -/
  zone : readLE S.start (a + 88#64) 8 = 0#64 ∨ readLE S.start (a + 88#64) 8 = localZone
  /-- The compact target. -/
  bits : readLE S.start (a + 96#64) 4 = BitVec.ofNat 64 h.bits.toNat
  /-- The nonce. -/
  nonce : readLE S.start (a + 100#64) 4 = BitVec.ofNat 64 h.nonce.toNat

end BtcLean.Impl.ISA.X86.Go
