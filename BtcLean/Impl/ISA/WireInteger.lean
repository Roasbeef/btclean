import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The integers that btcd passes to binary.Write

  The hash type is a uint32, the version of a transaction is an int32 and an
  amount is an int64. encoding/binary writes the bytes of these values in
  little-endian order.
-/

namespace BtcLean.Impl.ISA.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The integer types that btcd passes to binary.Write. -/
inductive Integer
  /-- The type of the hash type. -/
  | uint32
  /-- The type of the version. -/
  | int32
  /-- The type of an amount. -/
  | int64

namespace Integer

/-- The number of bytes of a value. -/
def width : Integer → Nat
  | uint32 | int32 => 4
  | int64 => 8

/-- The bytes of a value in little-endian order. A shorter type takes the low
bytes of the word. -/
def encode (n : Integer) (v : Word) : List UInt8 :=
  Serialize.encodeBitVecLE n.width (v.setWidth (8 * n.width))

/-- A uint32 with the same low bytes has the same encoding. -/
theorem encode_word {n : Integer} {v : Word} {x : UInt32} (four : n.width = 4)
    (same : v.truncate 32 = x.toBitVec) : n.encode v = Serialize.Codec.encode x := by
  change _ = Serialize.encodeBitVecLE 4 x.toBitVec
  rw [← same]
  cases n
  · rfl
  · rfl
  cases four

/-- The bytes at an address are the encoding of the value that a load finds there. -/
theorem argument (n : Integer) (m : Memory) (a : Word) :
    ShaReply.argument m a (word n.width) = n.encode (readLE m a n.width) := by
  cases n
  · exact (SerializerWord.read32 (v := ⟨(readLE m a 4).truncate 32⟩) rfl).trans
      (encode_word rfl rfl).symm
  · exact (SerializerWord.read32 (v := ⟨(readLE m a 4).truncate 32⟩) rfl).trans
      (encode_word rfl rfl).symm
  exact SerializerWord.read64 (v := ⟨readLE m a 8⟩) rfl

/-- The number of these bytes. -/
theorem encode_length (n : Integer) (v : Word) : (n.encode v).length = n.width :=
  Serialize.encodeBitVecLE_length _ _

end Integer

end BtcLean.Impl.ISA.Wire
