import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.GoSliceCall

/-!
  # The element types of the RV64 table allocations

  shallowCopyTx allocates two tables of pointers and two arrays of records.
  getStack allocates an array of slice headers for the stack of a P2SH spend.
  opcodeCheckMultiSig allocates one for its keys, and a table of pointers for
  its signatures.
  Each allocation names its element type by a linked descriptor.

  Checked claims:
  * The linked type descriptors have the sizes and the alignment that the
    contract uses.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The element type of an allocation. -/
structure Element where
  /-- The address of its linked descriptor. -/
  base : Word
  /-- The bytes of the descriptor. -/
  image : Array (BitVec 8)
  /-- The size of one element. -/
  width : Nat

/-- The element types of the transaction copy, the slice header and the
pointer to a signature record. -/
def elements : List Element :=
  [⟨btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType, 8⟩,
    ⟨btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType, 8⟩,
    ⟨btcdRV64TxInTypeBase, btcdRV64TxInType, 96⟩,
    ⟨btcdRV64TxOutTypeBase, btcdRV64TxOutType, 32⟩,
    ⟨btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType, 24⟩,
    ⟨btcdRV64ParsedSigPointerTypeBase, btcdRV64ParsedSigPointerType, 8⟩]

/-- Each descriptor starts with the size of the element, and its byte 21 is
the alignment. -/
theorem elements_described : ∀ e ∈ elements,
    e.image.toList.take 8 = BitVec.ofNat 8 e.width :: List.replicate 7 0 ∧
      e.image[21]? = some 8 := by decide

end BtcLean.Impl.ISA.RV64
