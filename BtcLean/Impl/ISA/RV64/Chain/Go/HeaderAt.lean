import BtcLean.Block.BlockHeader
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # A block header of btcd in memory

  The structure wire.BlockHeader has 104 bytes. Its time is a time.Time of
  three words: the nanoseconds, the seconds since the year 1 and the time
  zone. The constructor time.Unix stores no nanoseconds here.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The seconds between the year 1 and the Unix epoch. -/
def epoch : Nat := 62135596800

/-- The address of the local time zone. -/
abbrev localZone : Word := 0xa89c60#64

/-- The structure at `a` is this header. -/
structure HeaderAt (G : Program) (S : Given) (a : Word) (h : BlockHeader) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (a, 104)
  /-- No function changes it. -/
  own : Within S.I (a, 104)
  /-- The version. -/
  version : readLE S.start a 4 = BitVec.ofNat 64 h.version.toNat
  /-- The hash of the previous block. -/
  previous : Text G S (a + 4#64) h.prevBlockHash.bytes
  /-- The merkle root. -/
  root : Text G S (a + 36#64) h.merkleRoot.bytes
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

end BtcLean.Impl.ISA.RV64.Go
