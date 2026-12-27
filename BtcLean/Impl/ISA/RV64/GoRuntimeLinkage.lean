import BtcLean.Impl.ISA.RV64.BufferLinked
import BtcLean.Impl.ISA.RV64.GrowNeeds
import BtcLean.Impl.ISA.RV64.HashBRun
import BtcLean.Impl.ISA.RV64.TagHashNeeds

/-!
  # The linked code that the example states of btcd run on RV64

  The proofs about signature hashes use the wire writers, two methods of
  bytes.Buffer, TaggedHash and HashB. The example states run the linked code of
  these functions. This module lists the code, the constants and the cells that a
  memory must hold for this.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code of the writers, of the buffer and of the hash functions, with the entries of the
routines that they call. -/
def linkedTexts : List (Word × Array (BitVec 8)) :=
  BufferGrow.texts ++ Wire.writerTexts ++ Wire.texts ++ Wire.borrowTexts ++ Wire.deferTexts ++
    Wire.tagTexts ++ TagHash.codes ++
    [(btcdRV64WriteOutPointBase, btcdRV64WriteOutPoint),
      (btcdRV64WriteOutPointDeferBase, btcdRV64WriteOutPointDefer),
      (btcdRV64PutUint32Base, btcdRV64PutUint32), (btcdRV64PutUint64Base, btcdRV64PutUint64),
      (btcdRV64BufferWriteBase, btcdRV64BufferWrite),
      (btcdRV64BufferWriteByteBase, btcdRV64BufferWriteByte),
      (btcdRV64HashBBase, btcdRV64HashB)]

/-- The type descriptors and the method tables that this code reads. -/
def linkedConstants : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteTypeBase, btcdRV64ByteType),
    (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab),
    (btcdRV64WriterITabBase, btcdRV64WriterITab), (btcdRV64Uint32TypeBase, btcdRV64Uint32Type),
    (btcdRV64Int32TypeBase, btcdRV64Int32Type), (btcdRV64Int64TypeBase, btcdRV64Int64Type),
    (btcdRV64BinaryLowHashBase, btcdRV64BinaryLowHash),
    (btcdRV64BinaryHighHashBase, btcdRV64BinaryHighHash),
    (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type), (GoType.hash.base, GoType.hash.image),
    (btcdRV64TagMapTypeBase, btcdRV64TagMapType)]

/-- The memory holds the linked code and what the code reads. The start of the process
built the table of tag hashes. -/
structure Linkage (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The code. -/
  texts : ∀ t ∈ linkedTexts, Linked p I m t
  /-- The constants. -/
  constants : ∀ t ∈ linkedConstants, Constant p I m t
  /-- The write barrier is off. -/
  quiet : Method.Quiet p I m
  /-- The variable that holds the channel of small buffers. -/
  pool : Span (fun x => p.readable x ∧ I x) btcdRV64BinarySerializer 8
  /-- The variable that holds the address of the table. -/
  cell : Span (fun x => p.readable x ∧ I x) btcdRV64PrecomputedTags 8
  /-- The table of tag hashes. -/
  tags : TagMap p I m (readLE m btcdRV64PrecomputedTags 8)
  /-- The zero value that a lookup returns for an unknown key. -/
  zero : Span (fun x => p.readable x ∧ I x) btcdRV64ZeroValue 32

end BtcLean.Impl.ISA.RV64.Runtime
