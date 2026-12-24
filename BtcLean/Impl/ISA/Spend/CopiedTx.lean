import BtcLean.Impl.ISA.Spend.BodyRanges
import BtcLean.Impl.ISA.Spend.CopiedRows
import BtcLean.Impl.ISA.Spend.CopyBlocks

/-!
  # The records of a copied transaction

  shallowCopyTx copies the input records and the output records. The script
  bytes stay where they are.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The copy of the input records of `tx`. -/
def CopyBlocks.inputs (b : CopyBlocks) (m : Memory) (tx : Word) : TableCopy :=
  ⟨b.inRow, b.ins, 96, count m (tx + 8), entry m (tx + 8)⟩

/-- The copy of the output records of `tx`. -/
def CopyBlocks.outputs (b : CopyBlocks) (m : Memory) (tx : Word) : TableCopy :=
  ⟨b.outRow, b.outs, 32, count m (tx + 32), entry m (tx + 32)⟩

/-- The four blocks hold copies of the records of `tx` in `m`. -/
structure CopiedTx (b : CopyBlocks) (m heap : Memory) (tx : Word) : Prop where
  /-- The inputs. -/
  input : (b.inputs m tx).Copied m heap
  /-- The outputs. -/
  output : (b.outputs m tx).Copied m heap
  /-- No two blocks overlap. -/
  apart : (b.ranges (count m (tx + 8)) (count m (tx + 32))).Pairwise
    fun a b => DisjointRead a.1 a.2 b.1 b.2

end BtcLean.Impl.ISA.Spend
