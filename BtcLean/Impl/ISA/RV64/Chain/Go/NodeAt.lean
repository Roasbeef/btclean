import BtcLean.Block.BlockHash
import BtcLean.Consensus.Header.Version
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # A node of btcd's block index in memory

  The structure blockNode has 120 bytes. The first two words point to the parent
  and to an earlier ancestor. The last word has the status of the block, which
  is the only field that can change.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The object at `a` is the node of the block at height `n` with the header
`h`. -/
structure NodeAt (G : Program) (S : Given) (a : Word) (h : BlockHeader) (n : Nat) : Prop where
  /-- The pointer is not nil. -/
  some : a ≠ 0#64
  /-- The object can be read. -/
  shown : Shown G.p.readable 8 (a, 120)
  /-- No function changes it, except for the status. -/
  own : Within S.I (a, 112)
  /-- The hash of the block. -/
  hash : Text G S (a + 16#64) h.hash.bytes
  /-- The height. -/
  height : readLE S.start (a + 56#64) 4 = BitVec.ofNat 64 n
  /-- The next height is a positive 32-bit integer. -/
  low : n + 1 < 2 ^ 31
  /-- The version. -/
  version : readLE S.start (a + 60#64) 4 = BitVec.ofNat 64 h.version.toNat
  /-- The compact target. -/
  bits : readLE S.start (a + 64#64) 4 = BitVec.ofNat 64 h.bits.toNat
  /-- The nonce. -/
  nonce : readLE S.start (a + 68#64) 4 = BitVec.ofNat 64 h.nonce.toNat
  /-- The time in seconds since 1970. -/
  time : readLE S.start (a + 72#64) 8 = BitVec.ofNat 64 h.time.toNat
  /-- The merkle root. -/
  root : Text G S (a + 80#64) h.merkleRoot.bytes

/-- The version as a signed number. -/
theorem version_signed (h : BlockHeader) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat))).toInt =
      h.signedVersion := by
  have same : BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat) = h.version.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := h.version.toNat_lt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
    omega
  rw [same, BitVec.toInt_signExtend_of_le (by decide)]
  rfl

end BtcLean.Impl.ISA.RV64.Go
