import BtcLean.Impl.ISA.RV64.CloneTables
import BtcLean.Impl.ISA.RV64.ExecuteCloneActive
import BtcLean.Impl.ISA.RV64.ExecuteCloneByte
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputCopy
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputPut
import BtcLean.Impl.ISA.RV64.ExecuteClonePut
import BtcLean.Impl.ISA.RV64.ExecuteCloneRecord
import BtcLean.Impl.ISA.Spend.TablePass

/-!
  # The surroundings of an RV64 shallowCopyTx loop

  Both copy loops walk one array of records through a table of pointers. This
  module states what a loop relies on.

  Checked claims:
  * The new arrays contain no byte that was in use.
  * They lie apart from the original records.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k j : Nat} {a b x row table : Word} {s t : State}

/-- The copy of the inputs into a new array. -/
def inputs (c : Call) (m : Memory) (row table : Word) : TableCopy :=
  ⟨row, table, 96, count m (c.tx + 8), entry m (c.tx + 8)⟩

/-- The copy of the outputs into a new array. -/
def outputs (c : Call) (m : Memory) (row table : Word) : TableCopy :=
  ⟨row, table, 32, count m (c.tx + 32), entry m (c.tx + 32)⟩

/-- What a loop needs from its surroundings. The memory m is the one at the
entry of the routine, and heap the one at the start of the loop. -/
structure Loop (p : Permissions) (H : GoHeap) (c : Call) (d : TableCopy) (from_ : Word)
    (m heap : Memory) : Prop where
  /-- The array of records. -/
  rows : Block p H m heap d.rows (d.width * d.size)
  /-- The table of pointers. -/
  table : Block p H m heap d.table (8 * d.size)
  /-- They do not overlap. -/
  apart : DisjointRead d.rows (d.width * d.size) d.table (8 * d.size)
  /-- The original table. -/
  origin : Span (Input p H c m) from_ (8 * d.size)
  /-- It is aligned. -/
  lined : from_.toNat % 8 = 0
  /-- It leads to the originals. -/
  lead : ∀ j < d.size, readLE m (from_ + word (8 * j)) 8 = d.src j
  /-- The originals. -/
  src : ∀ j < d.size, Span (Input p H c m) (d.src j) d.width
  /-- They are aligned. -/
  srcLined : ∀ j < d.size, (d.src j).toNat % 8 = 0

variable {d : TableCopy} {from_ : Word}

/-- No byte of the new arrays was in use when the loop started. -/
theorem Loop.fresh (loop : Loop p H c d from_ m heap) :
    ∀ r ∈ d.writes, ∀ i < r.2, ¬H.live m (r.1 + word i) := by
  intro r mem
  simp only [TableCopy.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact loop.rows.fresh
  exact loop.table.fresh

/-- The arrays lie apart from the originals. -/
theorem Loop.gap (loop : Loop p H c d from_ m heap) : d.Apart where
  rows := by have := loop.rows.read.1; omega
  table := by have := loop.table.read.1; omega
  gap := loop.apart
  src j hj r mem := GoHeap.free_apart (loop.fresh r mem)
    ((loop.src j hj).mono fun _ h => h.safe.live)

end BtcLean.Impl.ISA.RV64.Clone
