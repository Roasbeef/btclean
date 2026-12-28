import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Linked code of block validation: BtcdJumpsRV64

  Verification/ISA copies these bytes from the pinned executables. The rows of
  Verification/ISA/blocks.tsv select them. Add the bias of the loader to the
  addresses of the Core binaries. The addresses of the btcd binaries are fixed.
-/

namespace BtcLean.Impl.ISA.BlockImages

set_option maxRecDepth 65536

/-- Linked address of runtime.newobject-tramp1. -/
def btcdRV64NewObjectJumpBase : BitVec 64 := 0x22b9c0

/-- Bytes of runtime.newobject-tramp1 in increasing address order. -/
def btcdRV64NewObjectJump : Array (BitVec 8) := #[
    0x97, 0xef, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0x58]

/-- Linked address of runtime.makeslice-tramp1. -/
def btcdRV64MakeSliceJumpBase : BitVec 64 := 0x288eb0

/-- Bytes of runtime.makeslice-tramp1 in increasing address order. -/
def btcdRV64MakeSliceJump : Array (BitVec 8) := #[
    0x97, 0x5f, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0x4b]

/-- Linked address of runtime.memmove-tramp1. -/
def btcdRV64MemmoveJumpBase : BitVec 64 := 0x285c68

/-- Bytes of runtime.memmove-tramp1 in increasing address order. -/
def btcdRV64MemmoveJump : Array (BitVec 8) := #[
    0x97, 0xcf, 0xdf, 0xff, 0x67, 0x80, 0x8f, 0x35]

/-- Linked address of runtime.convT-tramp1. -/
def btcdRV64ConvTJumpBase : BitVec 64 := 0x22b9d0

/-- Bytes of runtime.convT-tramp1 in increasing address order. -/
def btcdRV64ConvTJump : Array (BitVec 8) := #[
    0x97, 0xbf, 0xdf, 0xff, 0x67, 0x80, 0x8f, 0x47]

/-- Linked address of runtime.convT32-tramp1. -/
def btcdRV64ConvT32JumpBase : BitVec 64 := 0x25b3a0

/-- Bytes of runtime.convT32-tramp1 in increasing address order. -/
def btcdRV64ConvT32Jump : Array (BitVec 8) := #[
    0x97, 0xcf, 0xdc, 0xff, 0x67, 0x80, 0x8f, 0xbb]

/-- Linked address of runtime.convT64-tramp1. -/
def btcdRV64ConvT64JumpBase : BitVec 64 := 0x2805b8

/-- Bytes of runtime.convT64-tramp1 in increasing address order. -/
def btcdRV64ConvT64Jump : Array (BitVec 8) := #[
    0x97, 0xaf, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0xdd]

/-- Linked address of runtime.convTslice-tramp1. -/
def btcdRV64ConvTSliceJumpBase : BitVec 64 := 0x2820e0

/-- Bytes of runtime.convTslice-tramp1 in increasing address order. -/
def btcdRV64ConvTSliceJump : Array (BitVec 8) := #[
    0x97, 0x8f, 0xdf, 0xff, 0x67, 0x80, 0x8f, 0x38]

/-- Linked address of runtime.gcWriteBarrier1-tramp1. -/
def btcdRV64Barrier1JumpBase : BitVec 64 := 0x285060

/-- Bytes of runtime.gcWriteBarrier1-tramp1 in increasing address order. -/
def btcdRV64Barrier1Jump : Array (BitVec 8) := #[
    0x97, 0xdf, 0xdf, 0xff, 0x67, 0x80, 0x8f, 0xdb]

/-- Linked address of runtime.gcWriteBarrier2-tramp1. -/
def btcdRV64Barrier2JumpBase : BitVec 64 := 0x2833b8

/-- Bytes of runtime.gcWriteBarrier2-tramp1 in increasing address order. -/
def btcdRV64Barrier2Jump : Array (BitVec 8) := #[
    0x97, 0xff, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0xa7]

/-- Linked address of runtime.gcWriteBarrier4-tramp1. -/
def btcdRV64Barrier4JumpBase : BitVec 64 := 0x29d0f8

/-- Bytes of runtime.gcWriteBarrier4-tramp1 in increasing address order. -/
def btcdRV64Barrier4Jump : Array (BitVec 8) := #[
    0x97, 0x5f, 0xde, 0xff, 0x67, 0x80, 0x0f, 0xd5]

/-- Linked address of runtime.wbMove-tramp1. -/
def btcdRV64BarrierMoveJumpBase : BitVec 64 := 0x244cb0

/-- Bytes of runtime.wbMove-tramp1 in increasing address order. -/
def btcdRV64BarrierMoveJump : Array (BitVec 8) := #[
    0x97, 0x6f, 0xde, 0xff, 0x67, 0x80, 0x0f, 0x8e]

/-- Linked address of fmt.Sprintf-tramp1. -/
def btcdRV64SprintfJumpBase : BitVec 64 := 0x2d9260

/-- Bytes of fmt.Sprintf-tramp1 in increasing address order. -/
def btcdRV64SprintfJump : Array (BitVec 8) := #[
    0x97, 0x4f, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0xa9]

/-- Linked address of sort.Sort-tramp0. -/
def btcdRV64SortJumpBase : BitVec 64 := 0x2dd458

/-- Bytes of sort.Sort-tramp0 in increasing address order. -/
def btcdRV64SortJump : Array (BitVec 8) := #[
    0x97, 0x8f, 0xe9, 0xff, 0x67, 0x80, 0x0f, 0x9b]

/-- Linked address of time.Time.After-tramp1. -/
def btcdRV64TimeAfterJumpBase : BitVec 64 := 0x2de680

/-- Bytes of time.Time.After-tramp1 in increasing address order. -/
def btcdRV64TimeAfterJump : Array (BitVec 8) := #[
    0x97, 0x5f, 0xdd, 0xff, 0x67, 0x80, 0x0f, 0xa5]

/-- Linked address of time.Time.Before-tramp1. -/
def btcdRV64TimeBeforeJumpBase : BitVec 64 := 0x2ee0e0

/-- Bytes of time.Time.Before-tramp1 in increasing address order. -/
def btcdRV64TimeBeforeJump : Array (BitVec 8) := #[
    0x97, 0x5f, 0xdc, 0xff, 0x67, 0x80, 0x8f, 0x08]

/-- Linked address of time.Time.Equal-tramp0. -/
def btcdRV64TimeEqualJumpBase : BitVec 64 := 0x2b51e0

/-- Bytes of time.Time.Equal-tramp0 in increasing address order. -/
def btcdRV64TimeEqualJump : Array (BitVec 8) := #[
    0x97, 0xef, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0x02]

/-- Linked address of time.Time.Add-tramp1. -/
def btcdRV64TimeAddJumpBase : BitVec 64 := 0x2ec5f8

/-- Bytes of time.Time.Add-tramp1 in increasing address order. -/
def btcdRV64TimeAddJump : Array (BitVec 8) := #[
    0x97, 0x7f, 0xdc, 0xff, 0x67, 0x80, 0x0f, 0x7b]

/-- Linked address of math/big.nat.setBytes-tramp0. -/
def btcdRV64NatSetBytesJumpBase : BitVec 64 := 0x270040

/-- Bytes of math/big.nat.setBytes-tramp0 in increasing address order. -/
def btcdRV64NatSetBytesJump : Array (BitVec 8) := #[
    0x97, 0xbf, 0xea, 0xff, 0x67, 0x80, 0x8f, 0x41]

/-- Linked address of math/big.nat.lsh-tramp0. -/
def btcdRV64NatLshJumpBase : BitVec 64 := 0x2b5098

/-- Bytes of math/big.nat.lsh-tramp0 in increasing address order. -/
def btcdRV64NatLshJump : Array (BitVec 8) := #[
    0x97, 0x4f, 0xe6, 0xff, 0x67, 0x80, 0x8f, 0x17]

/-- Linked address of math/big.(*Int).Bytes-tramp0. -/
def btcdRV64BigBytesJumpBase : BitVec 64 := 0x26fcf8

/-- Bytes of math/big.(*Int).Bytes-tramp0 in increasing address order. -/
def btcdRV64BigBytesJump : Array (BitVec 8) := #[
    0x97, 0x6f, 0xea, 0xff, 0x67, 0x80, 0x0f, 0x76]

/-- Linked address of math/big.(*Int).Rsh-tramp0. -/
def btcdRV64BigRshJumpBase : BitVec 64 := 0x2dba90

/-- Bytes of math/big.(*Int).Rsh-tramp0 in increasing address order. -/
def btcdRV64BigRshJump : Array (BitVec 8) := #[
    0x97, 0xcf, 0xe3, 0xff, 0x67, 0x80, 0x8f, 0xcd]

/-- Linked address of math/big.(*Int).Add-tramp0. -/
def btcdRV64BigAddJumpBase : BitVec 64 := 0x26fce8

/-- Bytes of math/big.(*Int).Add-tramp0 in increasing address order. -/
def btcdRV64BigAddJump : Array (BitVec 8) := #[
    0x97, 0x6f, 0xea, 0xff, 0x67, 0x80, 0x0f, 0xd0]

/-- Linked address of math/big.(*Int).Div-tramp0. -/
def btcdRV64BigDivJumpBase : BitVec 64 := 0x2dbb40

/-- Bytes of math/big.(*Int).Div-tramp0 in increasing address order. -/
def btcdRV64BigDivJump : Array (BitVec 8) := #[
    0x97, 0xaf, 0xe3, 0xff, 0x67, 0x80, 0x8f, 0x3c]

/-- Linked address of math/big.(*Int).mul-tramp0. -/
def btcdRV64BigMulJumpBase : BitVec 64 := 0x26fcc8

/-- Bytes of math/big.(*Int).mul-tramp0 in increasing address order. -/
def btcdRV64BigMulJump : Array (BitVec 8) := #[
    0x97, 0x6f, 0xea, 0xff, 0x67, 0x80, 0x0f, 0x04]

/-- Linked address of math/big.(*Int).Cmp-tramp0. -/
def btcdRV64BigCmpJumpBase : BitVec 64 := 0x2dcb28

/-- Bytes of math/big.(*Int).Cmp-tramp0 in increasing address order. -/
def btcdRV64BigCmpJump : Array (BitVec 8) := #[
    0x97, 0x9f, 0xe3, 0xff, 0x67, 0x80, 0x8f, 0x76]

/-- Linked address of runtime.memequal-tramp1. -/
def btcdRV64MemequalJumpBase : BitVec 64 := 0x2128c0

/-- Bytes of runtime.memequal-tramp1 in increasing address order. -/
def btcdRV64MemequalJump : Array (BitVec 8) := #[
    0x97, 0x0f, 0xe0, 0xff, 0x67, 0x80, 0x0f, 0xcb]

/-- Linked address of runtime.rand-tramp1. -/
def btcdRV64RandJumpBase : BitVec 64 := 0x2ddc28

/-- Bytes of runtime.rand-tramp1 in increasing address order. -/
def btcdRV64RandJump : Array (BitVec 8) := #[
    0x97, 0xff, 0xd9, 0xff, 0x67, 0x80, 0x8f, 0x09]

/-- Linked address of runtime.mapaccess2-tramp1. -/
def btcdRV64MapFindJumpBase : BitVec 64 := 0x250c68

/-- Bytes of runtime.mapaccess2-tramp1 in increasing address order. -/
def btcdRV64MapFindJump : Array (BitVec 8) := #[
    0x97, 0xdf, 0xdc, 0xff, 0x67, 0x80, 0x0f, 0x9e]

/-- Linked address of runtime.mapassign-tramp1. -/
def btcdRV64MapInsertJumpBase : BitVec 64 := 0x250c78

/-- Bytes of runtime.mapassign-tramp1 in increasing address order. -/
def btcdRV64MapInsertJump : Array (BitVec 8) := #[
    0x97, 0xdf, 0xdc, 0xff, 0x67, 0x80, 0x0f, 0xc5]

/-- Linked address of runtime.growslice-tramp1. -/
def btcdRV64GrowSliceJumpBase : BitVec 64 := 0x2813d8

/-- Bytes of runtime.growslice-tramp1 in increasing address order. -/
def btcdRV64GrowSliceJump : Array (BitVec 8) := #[
    0x97, 0xdf, 0xdf, 0xff, 0x67, 0x80, 0x8f, 0x03]

/-- Linked address of runtime.gcWriteBarrier3-tramp1. -/
def btcdRV64Barrier3JumpBase : BitVec 64 := 0x283578

/-- Bytes of runtime.gcWriteBarrier3-tramp1 in increasing address order. -/
def btcdRV64Barrier3Jump : Array (BitVec 8) := #[
    0x97, 0xff, 0xdf, 0xff, 0x67, 0x80, 0x0f, 0x8c]

/-- The functions of BtcdJumpsRV64. -/
inductive BtcdJumpsRV64 where
  /-- See `btcdRV64NewObjectJump`. -/
  | newObjectJump
  /-- See `btcdRV64MakeSliceJump`. -/
  | makeSliceJump
  /-- See `btcdRV64MemmoveJump`. -/
  | memmoveJump
  /-- See `btcdRV64ConvTJump`. -/
  | convTJump
  /-- See `btcdRV64ConvT32Jump`. -/
  | convT32Jump
  /-- See `btcdRV64ConvT64Jump`. -/
  | convT64Jump
  /-- See `btcdRV64ConvTSliceJump`. -/
  | convTSliceJump
  /-- See `btcdRV64Barrier1Jump`. -/
  | barrier1Jump
  /-- See `btcdRV64Barrier2Jump`. -/
  | barrier2Jump
  /-- See `btcdRV64Barrier4Jump`. -/
  | barrier4Jump
  /-- See `btcdRV64BarrierMoveJump`. -/
  | barrierMoveJump
  /-- See `btcdRV64SprintfJump`. -/
  | sprintfJump
  /-- See `btcdRV64SortJump`. -/
  | sortJump
  /-- See `btcdRV64TimeAfterJump`. -/
  | timeAfterJump
  /-- See `btcdRV64TimeBeforeJump`. -/
  | timeBeforeJump
  /-- See `btcdRV64TimeEqualJump`. -/
  | timeEqualJump
  /-- See `btcdRV64TimeAddJump`. -/
  | timeAddJump
  /-- See `btcdRV64NatSetBytesJump`. -/
  | natSetBytesJump
  /-- See `btcdRV64NatLshJump`. -/
  | natLshJump
  /-- See `btcdRV64BigBytesJump`. -/
  | bigBytesJump
  /-- See `btcdRV64BigRshJump`. -/
  | bigRshJump
  /-- See `btcdRV64BigAddJump`. -/
  | bigAddJump
  /-- See `btcdRV64BigDivJump`. -/
  | bigDivJump
  /-- See `btcdRV64BigMulJump`. -/
  | bigMulJump
  /-- See `btcdRV64BigCmpJump`. -/
  | bigCmpJump
  /-- See `btcdRV64MemequalJump`. -/
  | memequalJump
  /-- See `btcdRV64RandJump`. -/
  | randJump
  /-- See `btcdRV64MapFindJump`. -/
  | mapFindJump
  /-- See `btcdRV64MapInsertJump`. -/
  | mapInsertJump
  /-- See `btcdRV64GrowSliceJump`. -/
  | growSliceJump
  /-- See `btcdRV64Barrier3Jump`. -/
  | barrier3Jump

/-- The image of each function. -/
def BtcdJumpsRV64.image : BtcdJumpsRV64 → CodeImage
  | .newObjectJump => ⟨btcdRV64NewObjectJumpBase, btcdRV64NewObjectJump⟩
  | .makeSliceJump => ⟨btcdRV64MakeSliceJumpBase, btcdRV64MakeSliceJump⟩
  | .memmoveJump => ⟨btcdRV64MemmoveJumpBase, btcdRV64MemmoveJump⟩
  | .convTJump => ⟨btcdRV64ConvTJumpBase, btcdRV64ConvTJump⟩
  | .convT32Jump => ⟨btcdRV64ConvT32JumpBase, btcdRV64ConvT32Jump⟩
  | .convT64Jump => ⟨btcdRV64ConvT64JumpBase, btcdRV64ConvT64Jump⟩
  | .convTSliceJump => ⟨btcdRV64ConvTSliceJumpBase, btcdRV64ConvTSliceJump⟩
  | .barrier1Jump => ⟨btcdRV64Barrier1JumpBase, btcdRV64Barrier1Jump⟩
  | .barrier2Jump => ⟨btcdRV64Barrier2JumpBase, btcdRV64Barrier2Jump⟩
  | .barrier4Jump => ⟨btcdRV64Barrier4JumpBase, btcdRV64Barrier4Jump⟩
  | .barrierMoveJump => ⟨btcdRV64BarrierMoveJumpBase, btcdRV64BarrierMoveJump⟩
  | .sprintfJump => ⟨btcdRV64SprintfJumpBase, btcdRV64SprintfJump⟩
  | .sortJump => ⟨btcdRV64SortJumpBase, btcdRV64SortJump⟩
  | .timeAfterJump => ⟨btcdRV64TimeAfterJumpBase, btcdRV64TimeAfterJump⟩
  | .timeBeforeJump => ⟨btcdRV64TimeBeforeJumpBase, btcdRV64TimeBeforeJump⟩
  | .timeEqualJump => ⟨btcdRV64TimeEqualJumpBase, btcdRV64TimeEqualJump⟩
  | .timeAddJump => ⟨btcdRV64TimeAddJumpBase, btcdRV64TimeAddJump⟩
  | .natSetBytesJump => ⟨btcdRV64NatSetBytesJumpBase, btcdRV64NatSetBytesJump⟩
  | .natLshJump => ⟨btcdRV64NatLshJumpBase, btcdRV64NatLshJump⟩
  | .bigBytesJump => ⟨btcdRV64BigBytesJumpBase, btcdRV64BigBytesJump⟩
  | .bigRshJump => ⟨btcdRV64BigRshJumpBase, btcdRV64BigRshJump⟩
  | .bigAddJump => ⟨btcdRV64BigAddJumpBase, btcdRV64BigAddJump⟩
  | .bigDivJump => ⟨btcdRV64BigDivJumpBase, btcdRV64BigDivJump⟩
  | .bigMulJump => ⟨btcdRV64BigMulJumpBase, btcdRV64BigMulJump⟩
  | .bigCmpJump => ⟨btcdRV64BigCmpJumpBase, btcdRV64BigCmpJump⟩
  | .memequalJump => ⟨btcdRV64MemequalJumpBase, btcdRV64MemequalJump⟩
  | .randJump => ⟨btcdRV64RandJumpBase, btcdRV64RandJump⟩
  | .mapFindJump => ⟨btcdRV64MapFindJumpBase, btcdRV64MapFindJump⟩
  | .mapInsertJump => ⟨btcdRV64MapInsertJumpBase, btcdRV64MapInsertJump⟩
  | .growSliceJump => ⟨btcdRV64GrowSliceJumpBase, btcdRV64GrowSliceJump⟩
  | .barrier3Jump => ⟨btcdRV64Barrier3JumpBase, btcdRV64Barrier3Jump⟩

end BtcLean.Impl.ISA.BlockImages
