import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.ShaWrites

/-!
  # What btcd's wire writers rely on, on x86-64

  The writers call each other and the Write method of the digest.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code of the writers. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64ShaWriteBase, btcdAMD64ShaWrite),
    (btcdAMD64WriteVarIntBufBase, btcdAMD64WriteVarIntBuf),
    (btcdAMD64WriteVarBytesBufBase, btcdAMD64WriteVarBytesBuf),
    (btcdAMD64WriteOutPointBufBase, btcdAMD64WriteOutPointBuf),
    (btcdAMD64WriteTxInBufBase, btcdAMD64WriteTxInBuf),
    (btcdAMD64WriteTxOutBufBase, btcdAMD64WriteTxOutBuf),
    (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody)]

/-- The code is loaded, and the library serves the calls of the digest with
`d` bytes of stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- Every address with a permission is a user address. -/
  user : Canonical p
  /-- The code of the writers. -/
  code : ∀ t ∈ texts, Linked p I start t
  /-- The methods of the digest. -/
  calls : ShaWrites p lib H d fee

end BtcLean.Impl.ISA.X86.Wire
