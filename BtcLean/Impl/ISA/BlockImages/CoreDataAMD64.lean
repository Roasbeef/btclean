import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Linked code of block validation: CoreDataAMD64

  Verification/ISA copies these bytes from the pinned executables. The rows of
  Verification/ISA/blocks.tsv select them. Add the bias of the loader to the
  addresses of the Core binaries. The addresses of the btcd binaries are fixed.
-/

namespace BtcLean.Impl.ISA.BlockImages

set_option maxRecDepth 65536

/-- Linked address of the constant. -/
def coreAMD64OnesBase : BitVec 64 := 0xc1aa40

/-- Bytes of the constant in increasing address order. -/
def coreAMD64Ones : Array (BitVec 8) := #[
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff]

/-- Linked address of the constant. -/
def coreAMD64OneBase : BitVec 64 := 0xc1b130

/-- Bytes of the constant in increasing address order. -/
def coreAMD64One : Array (BitVec 8) := #[
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00]

end BtcLean.Impl.ISA.BlockImages
