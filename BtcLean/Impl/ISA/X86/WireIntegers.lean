import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.WireTags

/-!
  # The integers that btcd passes to binary.Write on x86-64

  The hash type is a uint32, and the version of a transaction is an int32.
  encoding/binary selects the case of a type with the hash in its descriptor and
  a jump table. Both types take four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The types of four bytes that btcd passes to binary.Write. -/
inductive Integer
  /-- The type of the hash type. -/
  | uint32
  /-- The type of the version. -/
  | int32

namespace Integer

/-- The type descriptor. -/
def type : Integer → Word × Array (BitVec 8)
  | uint32 => (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type)
  | int32 => (btcdAMD64Int32TypeBase, btcdAMD64Int32Type)

/-- The hash in the type descriptor. -/
def hash : Integer → Word
  | uint32 => 0x16d806e3
  | int32 => 0x9412c3fa

/-- The entry in the jump table of intDataSize. -/
def size : Integer → Word × Array (BitVec 8)
  | uint32 => (btcdAMD64BinarySizeUint32Base, btcdAMD64BinarySizeUint32)
  | int32 => (btcdAMD64BinarySizeInt32Base, btcdAMD64BinarySizeInt32)

/-- The case in intDataSize. -/
def sized : Integer → Word
  | uint32 => btcdAMD64BinaryDataSizeBase + 588
  | int32 => btcdAMD64BinaryDataSizeBase + 38

/-- The entry in the jump table of encodeFast. -/
def fast : Integer → Word × Array (BitVec 8)
  | uint32 => (btcdAMD64BinaryFastUint32Base, btcdAMD64BinaryFastUint32)
  | int32 => (btcdAMD64BinaryFastInt32Base, btcdAMD64BinaryFastInt32)

/-- The case in encodeFast. -/
def chosen : Integer → Word
  | uint32 => btcdAMD64BinaryFastBase + 1145
  | int32 => btcdAMD64BinaryFastBase + 136

/-- The return address of the call in this case. -/
def after : Integer → Word
  | uint32 => btcdAMD64BinaryFastBase + 1187
  | int32 => btcdAMD64BinaryFastBase + 176

/-- The descriptor and the two table entries are loaded. -/
def Loaded (n : Integer) (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Constant p I start n.type ∧ Constant p I start n.size ∧ Constant p I start n.fast

end Integer

/-- The constants of the uint32 are among the constants of the hash type. -/
theorem Tags.unsigned {p : Permissions} {I : Word → Prop} {start : Memory} (h : Tags p I start) :
    Integer.uint32.Loaded p I start :=
  ⟨h.data (_, btcdAMD64Uint32Type) (by simp [tagTables]),
    h.data (_, btcdAMD64BinarySizeUint32) (by simp [tagTables]),
    h.data (_, btcdAMD64BinaryFastUint32) (by simp [tagTables])⟩

end BtcLean.Impl.ISA.X86.Wire
