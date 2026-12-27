import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.WireTags

/-!
  # The integers that btcd passes to binary.Write on x86-64

  The hash type is a uint32, the version of a transaction is an int32 and an
  amount is an int64. encoding/binary selects the case of a type with the hash in
  its descriptor and a jump table. The case calls a method of the byte order.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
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

/-- The method of the byte order that stores a value. -/
def put : Integer → Word × Array (BitVec 8)
  | uint32 | int32 => (btcdAMD64PutUint32Base, btcdAMD64PutUint32)
  | int64 => (btcdAMD64PutUint64Base, btcdAMD64PutUint64)

/-- The offset of this method in the table of the byte order. -/
def method : Integer → Word
  | uint32 | int32 => 32
  | int64 => 40

/-- The type descriptor. -/
def type : Integer → Word × Array (BitVec 8)
  | uint32 => (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type)
  | int32 => (btcdAMD64Int32TypeBase, btcdAMD64Int32Type)
  | int64 => (btcdAMD64Int64TypeBase, btcdAMD64Int64Type)

/-- The hash in the type descriptor. -/
def hash : Integer → Word
  | uint32 => 0x16d806e3
  | int32 => 0x9412c3fa
  | int64 => 0x66292243

/-- The entry in the jump table of intDataSize. -/
def size : Integer → Word × Array (BitVec 8)
  | uint32 => (btcdAMD64BinarySizeUint32Base, btcdAMD64BinarySizeUint32)
  | int32 => (btcdAMD64BinarySizeInt32Base, btcdAMD64BinarySizeInt32)
  | int64 => (btcdAMD64BinarySizeInt64Base, btcdAMD64BinarySizeInt64)

/-- The case in intDataSize. -/
def sized : Integer → Word
  | uint32 => btcdAMD64BinaryDataSizeBase + 588
  | int32 => btcdAMD64BinaryDataSizeBase + 38
  | int64 => btcdAMD64BinaryDataSizeBase + 406

/-- The entry in the jump table of encodeFast. -/
def fast : Integer → Word × Array (BitVec 8)
  | uint32 => (btcdAMD64BinaryFastUint32Base, btcdAMD64BinaryFastUint32)
  | int32 => (btcdAMD64BinaryFastInt32Base, btcdAMD64BinaryFastInt32)
  | int64 => (btcdAMD64BinaryFastInt64Base, btcdAMD64BinaryFastInt64)

/-- The case in encodeFast. -/
def chosen : Integer → Word
  | uint32 => btcdAMD64BinaryFastBase + 1145
  | int32 => btcdAMD64BinaryFastBase + 136
  | int64 => btcdAMD64BinaryFastBase + 806

/-- The return address of the call in this case. -/
def after : Integer → Word
  | uint32 => btcdAMD64BinaryFastBase + 1187
  | int32 => btcdAMD64BinaryFastBase + 176
  | int64 => btcdAMD64BinaryFastBase + 847

/-- The method, the descriptor and the two table entries are loaded. -/
def Loaded (n : Integer) (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start n.put ∧ Constant p I start n.type ∧ Constant p I start n.size ∧
    Constant p I start n.fast

end Integer

/-- What the uint32 needs is among the code and the constants of the hash type. -/
theorem Tags.unsigned {p : Permissions} {I : Word → Prop} {start : Memory} (h : Tags p I start) :
    Integer.uint32.Loaded p I start :=
  ⟨h.code (_, btcdAMD64PutUint32) (by simp [tagTexts]),
    h.data (_, btcdAMD64Uint32Type) (by simp [tagTables]),
    h.data (_, btcdAMD64BinarySizeUint32) (by simp [tagTables]),
    h.data (_, btcdAMD64BinaryFastUint32) (by simp [tagTables])⟩

end BtcLean.Impl.ISA.X86.Wire
