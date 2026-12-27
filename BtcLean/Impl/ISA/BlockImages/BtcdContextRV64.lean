import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Linked code of block validation: BtcdContextRV64

  Verification/ISA copies these bytes from the pinned executables. The rows of
  Verification/ISA/blocks.tsv select them. Add the bias of the loader to the
  addresses of the Core binaries. The addresses of the btcd binaries are fixed.
-/

namespace BtcLean.Impl.ISA.BlockImages

set_option maxRecDepth 65536

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).ChainParams. -/
def btcdRV64ChainParamsBase : BitVec 64 := 0x2f6f60

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).ChainParams in increasing address order. -/
def btcdRV64ChainParams : Array (BitVec 8) := #[
    0x08, 0x79, 0x67, 0x80, 0x00, 0x00]

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).BlocksPerRetarget. -/
def btcdRV64ChainIntervalBase : BitVec 64 := 0x2f6f70

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).BlocksPerRetarget in increasing address order. -/
def btcdRV64ChainInterval : Array (BitVec 8) := #[
    0x28, 0x5d, 0x67, 0x80, 0x00, 0x00]

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).MinRetargetTimespan. -/
def btcdRV64ChainMinTimespanBase : BitVec 64 := 0x2f6f80

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).MinRetargetTimespan in increasing address order. -/
def btcdRV64ChainMinTimespan : Array (BitVec 8) := #[
    0x28, 0x75, 0x67, 0x80, 0x00, 0x00]

/-- Linked address of github.com/btcsuite/btcd/blockchain.(*BlockChain).MaxRetargetTimespan. -/
def btcdRV64ChainMaxTimespanBase : BitVec 64 := 0x2f6f90

/-- Bytes of github.com/btcsuite/btcd/blockchain.(*BlockChain).MaxRetargetTimespan in increasing address order. -/
def btcdRV64ChainMaxTimespan : Array (BitVec 8) := #[
    0x28, 0x79, 0x67, 0x80, 0x00, 0x00]

/-- Linked address of the constant. -/
def btcdRV64OneValueTypeBase : BitVec 64 := 0x4aab60

/-- Bytes of the constant in increasing address order. -/
def btcdRV64OneValueType : Array (BitVec 8) := #[
    0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x6e, 0xdf, 0x95, 0xc2, 0x02, 0x08, 0x08, 0x11,
    0xd0, 0xce, 0x5c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe6, 0x5c, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x80, 0x45, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Linked address of the constant. -/
def btcdRV64TwoValuesTypeBase : BitVec 64 := 0x4aac20

/-- Bytes of the constant in increasing address order. -/
def btcdRV64TwoValuesType : Array (BitVec 8) := #[
    0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x0a, 0x0c, 0x4b, 0x4b, 0x02, 0x08, 0x08, 0x11,
    0xa8, 0x1d, 0x45, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe0, 0xe6, 0x5c, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x92, 0x45, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Linked address of the constant. -/
def btcdRV64ThreeValuesTypeBase : BitVec 64 := 0x4aad40

/-- Bytes of the constant in increasing address order. -/
def btcdRV64ThreeValuesType : Array (BitVec 8) := #[
    0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x83, 0xd1, 0xba, 0xae, 0x02, 0x08, 0x08, 0x11,
    0xb0, 0x1d, 0x45, 0x00, 0x00, 0x00, 0x00, 0x00, 0x98, 0xe8, 0x5c, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xa4, 0x45, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- The functions of BtcdContextRV64. -/
inductive BtcdContextRV64 where
  /-- See `btcdRV64ChainParams`. -/
  | chainParams
  /-- See `btcdRV64ChainInterval`. -/
  | chainInterval
  /-- See `btcdRV64ChainMinTimespan`. -/
  | chainMinTimespan
  /-- See `btcdRV64ChainMaxTimespan`. -/
  | chainMaxTimespan

/-- The image of each function. -/
def BtcdContextRV64.image : BtcdContextRV64 → CodeImage
  | .chainParams => ⟨btcdRV64ChainParamsBase, btcdRV64ChainParams⟩
  | .chainInterval => ⟨btcdRV64ChainIntervalBase, btcdRV64ChainInterval⟩
  | .chainMinTimespan => ⟨btcdRV64ChainMinTimespanBase, btcdRV64ChainMinTimespan⟩
  | .chainMaxTimespan => ⟨btcdRV64ChainMaxTimespanBase, btcdRV64ChainMaxTimespan⟩

end BtcLean.Impl.ISA.BlockImages
