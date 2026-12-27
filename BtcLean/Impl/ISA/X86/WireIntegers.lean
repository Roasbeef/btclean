import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.WireInteger
import BtcLean.Impl.ISA.X86.WireTags

/-!
  # The code for the integers of binary.Write on x86-64

  encoding/binary selects the case of a type with the hash in its descriptor
  and a jump table. The case calls a method of the byte order.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Wire (Integer)

namespace Integer

/-- The method of the byte order that stores a value. -/
def put : Integer → Word × Array (BitVec 8)
  | .uint32 | .int32 => (btcdAMD64PutUint32Base, btcdAMD64PutUint32)
  | .int64 => (btcdAMD64PutUint64Base, btcdAMD64PutUint64)

/-- The offset of this method in the table of the byte order. -/
def method : Integer → Word
  | .uint32 | .int32 => 32
  | .int64 => 40

/-- The type descriptor. -/
def type : Integer → Word × Array (BitVec 8)
  | .uint32 => (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type)
  | .int32 => (btcdAMD64Int32TypeBase, btcdAMD64Int32Type)
  | .int64 => (btcdAMD64Int64TypeBase, btcdAMD64Int64Type)

/-- The hash in the type descriptor. -/
def hash : Integer → Word
  | .uint32 => 0x16d806e3
  | .int32 => 0x9412c3fa
  | .int64 => 0x66292243

/-- The entry in the jump table of intDataSize. -/
def size : Integer → Word × Array (BitVec 8)
  | .uint32 => (btcdAMD64BinarySizeUint32Base, btcdAMD64BinarySizeUint32)
  | .int32 => (btcdAMD64BinarySizeInt32Base, btcdAMD64BinarySizeInt32)
  | .int64 => (btcdAMD64BinarySizeInt64Base, btcdAMD64BinarySizeInt64)

/-- The case in intDataSize. -/
def sized : Integer → Word
  | .uint32 => btcdAMD64BinaryDataSizeBase + 588
  | .int32 => btcdAMD64BinaryDataSizeBase + 38
  | .int64 => btcdAMD64BinaryDataSizeBase + 406

/-- The entry in the jump table of encodeFast. -/
def fast : Integer → Word × Array (BitVec 8)
  | .uint32 => (btcdAMD64BinaryFastUint32Base, btcdAMD64BinaryFastUint32)
  | .int32 => (btcdAMD64BinaryFastInt32Base, btcdAMD64BinaryFastInt32)
  | .int64 => (btcdAMD64BinaryFastInt64Base, btcdAMD64BinaryFastInt64)

/-- The case in encodeFast. -/
def chosen : Integer → Word
  | .uint32 => btcdAMD64BinaryFastBase + 1145
  | .int32 => btcdAMD64BinaryFastBase + 136
  | .int64 => btcdAMD64BinaryFastBase + 806

/-- The return address of the call in this case. -/
def after : Integer → Word
  | .uint32 => btcdAMD64BinaryFastBase + 1187
  | .int32 => btcdAMD64BinaryFastBase + 176
  | .int64 => btcdAMD64BinaryFastBase + 847

/-- The method, the descriptor and the two table entries are loaded. -/
def Loaded (n : Integer) (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (put n) ∧ Constant p I start (type n) ∧ Constant p I start (size n) ∧
    Constant p I start (fast n)

end Integer

/-- What the uint32 needs is among the code and the constants of the hash type. -/
theorem Tags.unsigned {p : Permissions} {I : Word → Prop} {start : Memory} (h : Tags p I start) :
    Integer.Loaded .uint32 p I start :=
  ⟨h.code (_, btcdAMD64PutUint32) (by simp [tagTexts]),
    h.data (_, btcdAMD64Uint32Type) (by simp [tagTables]),
    h.data (_, btcdAMD64BinarySizeUint32) (by simp [tagTables]),
    h.data (_, btcdAMD64BinaryFastUint32) (by simp [tagTables])⟩

end BtcLean.Impl.ISA.X86.Wire
