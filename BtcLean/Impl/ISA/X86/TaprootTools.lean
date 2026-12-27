import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.BufferRuns
import BtcLean.Impl.ISA.X86.GoType
import BtcLean.Impl.ISA.X86.ShaCalls
import BtcLean.Impl.ISA.X86.TagRuns
import BtcLean.Impl.ISA.X86.WireRuns
import BtcLean.Impl.ISA.X86.WriteRuns

/-!
  # The parts of the program that the BIP341 signature hash uses on x86-64

  The btcd function calls the allocator, the buffer methods, the digest, the
  wire writers and TaggedHash. This module lists the linked code, the constants
  and the contracts of those calls. They do not depend on the arguments.

  Checked claims:
  * The stack has room for a return address.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64TaprootSignatureHashBase

/-- The code that the function runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(here, btcdAMD64TaprootSignatureHash),
    (btcdAMD64WriteDigestExtensionsBase, btcdAMD64WriteDigestExtensions),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject),
    (btcdAMD64BufferWriteByteBase, btcdAMD64BufferWriteByte),
    (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite),
    (btcdAMD64BinaryWriteBase, btcdAMD64BinaryWrite),
    (btcdAMD64WriteOutPointBase, btcdAMD64WriteOutPoint),
    (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut),
    (btcdAMD64ShaResetBase, btcdAMD64ShaReset),
    (btcdAMD64TypeAssertBase, btcdAMD64TypeAssert),
    (btcdAMD64ShaSumBase, btcdAMD64ShaSum),
    (btcdAMD64TaggedHashBase, btcdAMD64TaggedHash)]

/-- The constants that the function or its callees read. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64WriterITabBase, btcdAMD64WriterITab),
    (btcdAMD64LittleEndianITabBase, btcdAMD64LittleEndianITab),
    (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type),
    (btcdAMD64Int32TypeBase, btcdAMD64Int32Type),
    (btcdAMD64HashITabBase, btcdAMD64HashITab),
    (btcdAMD64TapSighashTagBase, btcdAMD64TapSighashTag),
    (btcdAMD64TapSighashTextBase, btcdAMD64TapSighashText),
    (btcdAMD64ErrSighashTypeBase, btcdAMD64ErrSighashType),
    (btcdAMD64ErrSighashSingleBase, btcdAMD64ErrSighashSingle)]

/-- The code, the constants and the services. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The constants. -/
  constants : ∀ t ∈ constants, Constant p I start t
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I start (k.base, k.image)
  /-- The allocator serves its calls. -/
  makes : GoType.Makes p lib H e
  /-- Every run of a method of the buffer appends its argument. -/
  buffer : WriteRuns p lib H e most fee I start
  /-- The digest serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- Every run of a wire writer appends the bytes of its argument. -/
  wire : WireRuns p lib H e fee I start
  /-- Every run of a wire writer for a buffer appends the bytes of its argument. -/
  writers : BufferRuns p lib H e most fee I start
  /-- Every run of TaggedHash returns the tagged hash of its message. -/
  tagged : TagRuns p lib H e most fee I start
  /-- The stack has room for a direct callee and its return address. -/
  deep : 8 + e ≤ depth

/-- The stack has room for a return address. -/
theorem Tools.push {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee most : Nat}
    {I : Word → Prop} {start : Memory} (h : Tools p lib H depth I start e fee most) : 8 ≤ depth :=
  (Nat.le_add_right 8 e).trans h.deep

end BtcLean.Impl.ISA.X86.Taproot
