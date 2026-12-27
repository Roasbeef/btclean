import BtcLean.Impl.ISA.RV64.WireIntegers
import BtcLean.Impl.ISA.SpendImages

/-!
  # The loaded code of binary.Write on RV64

  binary.Write asks intDataSize for the width of the integer and encodeFast for
  its bytes. Both compare the hash in the type descriptor with constants. The
  descriptors and the method of the byte order depend on the integer and are
  listed in `Integer.Loaded`.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

/-- The code of binary.Write and its helpers. -/
def tagTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BinaryWriteBase, btcdRV64BinaryWrite),
    (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize),
    (btcdRV64BinaryFastBase, btcdRV64BinaryFast)]

/-- The type descriptor of byte and the method table of the byte order. -/
def tagTables : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteTypeBase, btcdRV64ByteType),
    (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab)]

/-- The code and the constants are loaded. -/
structure Tags (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- The code. -/
  code : ∀ t ∈ tagTexts, Linked p I start t
  /-- The constants. -/
  data : ∀ t ∈ tagTables, Constant p I start t

end BtcLean.Impl.ISA.RV64.Wire
