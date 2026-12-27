import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Linked code of block validation: BtcdContextAMD64

  Verification/ISA copies these bytes from the pinned executables. The rows of
  Verification/ISA/blocks.tsv select them. Add the bias of the loader to the
  addresses of the Core binaries. The addresses of the btcd binaries are fixed.
-/

namespace BtcLean.Impl.ISA.BlockImages

set_option maxRecDepth 65536

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).ChainParams. -/
def btcdAMD64ChainParamsBase : BitVec 64 := 0x7c5ec0

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).ChainParams in increasing address order. -/
def btcdAMD64ChainParams : Array (BitVec 8) := #[
    0x48, 0x8b, 0x40, 0x30, 0xc3]

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).BlocksPerRetarget. -/
def btcdAMD64ChainIntervalBase : BitVec 64 := 0x7c5ee0

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).BlocksPerRetarget in increasing address order. -/
def btcdAMD64ChainInterval : Array (BitVec 8) := #[
    0x8b, 0x40, 0x78, 0xc3]

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).MinRetargetTimespan. -/
def btcdAMD64ChainMinTimespanBase : BitVec 64 := 0x7c5f00

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).MinRetargetTimespan in increasing address order. -/
def btcdAMD64ChainMinTimespan : Array (BitVec 8) := #[
    0x48, 0x8b, 0x40, 0x68, 0xc3]

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).MaxRetargetTimespan. -/
def btcdAMD64ChainMaxTimespanBase : BitVec 64 := 0x7c5f20

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).MaxRetargetTimespan in increasing address order. -/
def btcdAMD64ChainMaxTimespan : Array (BitVec 8) := #[
    0x48, 0x8b, 0x40, 0x70, 0xc3]

/-- Linked address of the constant. -/
def btcdAMD64OneValueTypeBase : BitVec 64 := 0x9d1e60

/-- Bytes of the constant in increasing address order. -/
def btcdAMD64OneValueType : Array (BitVec 8) := #[
    0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x6e, 0xdf, 0x95, 0xc2, 0x02, 0x08, 0x08, 0x11,
    0xd0, 0x46, 0xaf, 0x00, 0x00, 0x00, 0x00, 0x00, 0x38, 0x5e, 0xaf, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xe1, 0x46, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Linked address of the constant. -/
def btcdAMD64TwoValuesTypeBase : BitVec 64 := 0x9d1f20

/-- Bytes of the constant in increasing address order. -/
def btcdAMD64TwoValuesType : Array (BitVec 8) := #[
    0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x0a, 0x0c, 0x4b, 0x4b, 0x02, 0x08, 0x08, 0x11,
    0x70, 0x8e, 0x97, 0x00, 0x00, 0x00, 0x00, 0x00, 0x18, 0x5f, 0xaf, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xf3, 0x46, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Linked address of the constant. -/
def btcdAMD64ThreeValuesTypeBase : BitVec 64 := 0x9d2040

/-- Bytes of the constant in increasing address order. -/
def btcdAMD64ThreeValuesType : Array (BitVec 8) := #[
    0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x83, 0xd1, 0xba, 0xae, 0x02, 0x08, 0x08, 0x11,
    0x78, 0x8e, 0x97, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd0, 0x60, 0xaf, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x05, 0x47, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- The functions of BtcdContextAMD64. -/
inductive BtcdContextAMD64 where
  /-- See `btcdAMD64ChainParams`. -/
  | chainParams
  /-- See `btcdAMD64ChainInterval`. -/
  | chainInterval
  /-- See `btcdAMD64ChainMinTimespan`. -/
  | chainMinTimespan
  /-- See `btcdAMD64ChainMaxTimespan`. -/
  | chainMaxTimespan

/-- The image of each function. -/
def BtcdContextAMD64.image : BtcdContextAMD64 → CodeImage
  | .chainParams => ⟨btcdAMD64ChainParamsBase, btcdAMD64ChainParams⟩
  | .chainInterval => ⟨btcdAMD64ChainIntervalBase, btcdAMD64ChainInterval⟩
  | .chainMinTimespan => ⟨btcdAMD64ChainMinTimespanBase, btcdAMD64ChainMinTimespan⟩
  | .chainMaxTimespan => ⟨btcdAMD64ChainMaxTimespanBase, btcdAMD64ChainMaxTimespan⟩

end BtcLean.Impl.ISA.BlockImages
