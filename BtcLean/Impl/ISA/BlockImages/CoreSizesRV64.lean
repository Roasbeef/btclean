import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Linked code of block validation: CoreSizesRV64

  Verification/ISA copies these bytes from the pinned executables. The rows of
  Verification/ISA/blocks.tsv select them. Add the bias of the loader to the
  addresses of the Core binaries. The addresses of the btcd binaries are fixed.
-/

namespace BtcLean.Impl.ISA.BlockImages

set_option maxRecDepth 65536

/-- Linked address of the constant. -/
def coreRV64MostSpentBase : BitVec 64 := 0x93cb40

/-- Bytes of the constant in increasing address order. -/
def coreRV64MostSpent : Array (BitVec 8) := #[
    0xe0, 0xb3, 0x6e, 0x30, 0x45, 0x3e, 0xeb, 0x06]

/-- Linked address of the constant. -/
def coreRV64MostUndoBase : BitVec 64 := 0x8f7358

/-- Bytes of the constant in increasing address order. -/
def coreRV64MostUndo : Array (BitVec 8) := #[
    0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x05]

end BtcLean.Impl.ISA.BlockImages
