import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types that btcd's merkle root allocates

  A call of `newobject` or `makeslice` passes the address of a type descriptor.
  Its first word is the size of the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The type descriptors are in memory. -/
structure MerkleTypes (S : Given) : Prop where
  /-- The type `[64]byte`. -/
  branches : Constant S btcdRV64BranchesTypeBase btcdRV64BranchesType
  /-- The type `uint8`. -/
  byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType
  /-- The type `bool`. -/
  bool : Constant S btcdRV64BoolTypeBase btcdRV64BoolType
  /-- The type `*btcutil.Tx`. -/
  txPointer : Constant S btcdRV64TxPointerTypeBase btcdRV64TxPointerType
  /-- The type `btcutil.Tx`. -/
  txBox : Constant S btcdRV64TxBoxTypeBase btcdRV64TxBoxType

end BtcLean.Impl.ISA.RV64.Chain
