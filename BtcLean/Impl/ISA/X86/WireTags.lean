import BtcLean.Impl.ISA.BinaryWriterImages
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # What binary.Write relies on, on x86-64

  The callback of calcSignatureHash writes the hash type with binary.Write.
  The function looks at the type of the value, so it needs type descriptors
  and jump tables.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code of binary.Write and its helpers. -/
def tagTexts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64CalcSignatureHashFuncBase, btcdAMD64CalcSignatureHashFunc),
    (btcdAMD64BinaryWriteBase, btcdAMD64BinaryWrite),
    (btcdAMD64BinaryDataSizeBase, btcdAMD64BinaryDataSize),
    (btcdAMD64BinaryFastBase, btcdAMD64BinaryFast), (btcdAMD64PutUint32Base, btcdAMD64PutUint32)]

/-- The type descriptor of uint32, the method table of the byte order and the
two table entries for uint32. -/
def tagTables : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type),
    (btcdAMD64LittleEndianITabBase, btcdAMD64LittleEndianITab),
    (btcdAMD64BinarySizeUint32Base, btcdAMD64BinarySizeUint32),
    (btcdAMD64BinaryFastUint32Base, btcdAMD64BinaryFastUint32)]

/-- The code and the constants are loaded. -/
structure Tags (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- Every address with a permission is a user address. -/
  user : Canonical p
  /-- The code. -/
  code : ∀ t ∈ tagTexts, Linked p I start t
  /-- The constants. -/
  data : ∀ t ∈ tagTables, Constant p I start t

end BtcLean.Impl.ISA.X86.Wire
