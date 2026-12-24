import BtcLean.Impl.ISA.Spend.CopiedTx
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The result of shallowCopyTx on x86-64

  The routine returns the header of the copy in eight registers.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (CopyBlocks CopiedTx)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers `r` hold the header of a copy of the transaction at `tx`. The
copy lies in the new blocks `b`. -/
structure Cloned (p : Permissions) (H : GoHeap) (tx : Word) (b : CopyBlocks) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The version. -/
  version : r 0 = readLE m tx 4
  /-- The input table with its length and capacity. -/
  ins : r 3 = b.ins ∧ r 1 = word (count m (tx + 8)) ∧ r 7 = word (count m (tx + 8))
  /-- The output table with its length and capacity. -/
  outs : r 6 = b.outs ∧ r 8 = word (count m (tx + 32)) ∧ r 9 = word (count m (tx + 32))
  /-- The lock time. -/
  lockTime : r 10 = readLE m (tx + 56) 4
  /-- The records. -/
  records : CopiedTx b m heap tx
  /-- The blocks are new. -/
  fresh : ∀ q ∈ b.ranges (count m (tx + 8)) (count m (tx + 32)), New p H q.1 q.2 m heap

end BtcLean.Impl.ISA.X86.Clone
