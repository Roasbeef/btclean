/-!
  # Linked btcd type descriptor of the transaction hashes

  Verification/ISA extracts this descriptor from the two pinned btcd binaries.
  newTxSigHashes asks the allocator for an object of this type.
-/

namespace BtcLean.Impl.ISA.SpendImages

/-- Linked address of SigHashesType. -/
def btcdRV64SigHashesTypeBase : BitVec 64 := 0x50a680

/-- File-backed bytes of SigHashesType in increasing address order. -/
def btcdRV64SigHashesType : Array (BitVec 8) := #[
    0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xf0, 0xd5, 0xe7, 0xce, 0x0f, 0x01, 0x01, 0x19]

/-- Linked address of SigHashesType. -/
def btcdAMD64SigHashesTypeBase : BitVec 64 := 0xa31d60

/-- File-backed bytes of SigHashesType in increasing address order. -/
def btcdAMD64SigHashesType : Array (BitVec 8) := #[
    0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xf0, 0xd5, 0xe7, 0xce, 0x0f, 0x01, 0x01, 0x19]

end BtcLean.Impl.ISA.SpendImages
