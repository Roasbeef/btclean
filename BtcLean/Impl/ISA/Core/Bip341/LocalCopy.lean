import BtcLean.Impl.ISA.SerializerAmount

/-!
  # Fields that are hashed from a local copy

  Checked claims:
  * One stored byte is read back as itself.
  * Four stored bytes are the little-endian encoding of the integer.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Serialize

/-- One stored byte is its low byte. -/
theorem byte_copy (m : Memory) (a v : Word) :
    ShaReply.argument (storeLE 1 m a v) a (BitVec.ofNat 64 1) =
      [UInt8.ofBitVec (v.truncate 8)] := by
  simp [ShaReply.argument, storeLE]

/-- A stored word is the encoding of its low half. -/
theorem word_copy (m : Memory) (a : Word) {v : Word} {x : UInt32}
    (h : v.truncate 32 = x.toBitVec) :
    ShaReply.argument (storeLE 4 m a v) a (BitVec.ofNat 64 4) = Codec.encode x := by
  refine SerializerWord.read32 (v := x) ?_
  rw [Btcd.RiscV.readLE_store32]
  simpa using h

end BtcLean.Impl.ISA.Core.Bip341
