import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types that btcd's merkle root allocates on x86-64

  A call of `newobject` or `makeslice` passes the address of a type descriptor.
  Its first word is the size of the object.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Constant Given)

/-- The type descriptors are in memory. -/
structure MerkleTypes (S : Given) : Prop where
  /-- The type `[64]byte`. -/
  branches : Constant S btcdAMD64BranchesTypeBase btcdAMD64BranchesType
  /-- The type `uint8`. -/
  byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType
  /-- The type `bool`. -/
  bool : Constant S btcdAMD64BoolTypeBase btcdAMD64BoolType
  /-- The type `*btcutil.Tx`. -/
  txPointer : Constant S btcdAMD64TxPointerTypeBase btcdAMD64TxPointerType
  /-- The type `btcutil.Tx`. -/
  txBox : Constant S btcdAMD64TxBoxTypeBase btcdAMD64TxBoxType

end BtcLean.Impl.ISA.X86.Chain
