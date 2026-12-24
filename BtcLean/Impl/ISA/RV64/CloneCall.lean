import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.Spend.RowPass
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The addresses of one RV64 shallowCopyTx call

  The caller chooses the stack pointer, the transaction and the return link.
  This module also lists the linked code, the type descriptors and the cost on
  the heap.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (rowAt)
open BtcLean.Impl.ISA.Spend.TxRead

/-- The addresses of one call. -/
structure Call where
  /-- The base of the 232-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The transaction. -/
  tx : Word

/-- The code of the copy and the entry of the allocation. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice)]

/-- The type descriptors of the four allocations. -/
def types : List (Word × Array (BitVec 8)) :=
  [(btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType),
    (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType),
    (btcdRV64TxInTypeBase, btcdRV64TxInType),
    (btcdRV64TxOutTypeBase, btcdRV64TxOutType)]

/-- What the four allocations take from the heap. -/
def cost (H : GoHeap) (m : Memory) (tx : Word) : Nat :=
  H.charge (8 * count m (tx + 8)) + H.charge (8 * count m (tx + 32)) +
    H.charge (96 * count m (tx + 8)) + H.charge (32 * count m (tx + 32))

end BtcLean.Impl.ISA.RV64.Clone
