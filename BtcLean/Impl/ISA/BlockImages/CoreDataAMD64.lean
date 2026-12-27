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

/-- Linked address of the constant. -/
def coreAMD64HeaderTextsBase : BitVec 64 := 0xc1687f

/-- Bytes of the constant in increasing address order. -/
def coreAMD64HeaderTexts : Array (BitVec 8) := #[
    0x70, 0x72, 0x6f, 0x6f, 0x66, 0x20, 0x6f, 0x66, 0x20, 0x77, 0x6f, 0x72,
    0x6b, 0x20, 0x66, 0x61, 0x69, 0x6c, 0x65, 0x64, 0x00, 0x68, 0x69, 0x67,
    0x68, 0x2d, 0x68, 0x61, 0x73, 0x68, 0x00]

end BtcLean.Impl.ISA.BlockImages
