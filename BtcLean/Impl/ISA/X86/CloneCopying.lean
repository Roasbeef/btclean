import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.Spend.CopiedRows
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.GoKept

/-!
  # A copy loop of shallowCopyTx on x86-64 in progress

  Both loops of the routine write only an array of records and a table of
  pointers that the routine has just allocated.

  Checked claims:
  * A turn that copies one record and stores its pointer keeps the frame, the
    inputs and the earlier copies.
  * After the last turn the array is a copy of the original records.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (TableCopy)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory after the first `j` turns. The loop started in the memory
`heap`, and the routine started in the memory `mem`. -/
structure Copying (p : Permissions) (H : GoHeap) (L : Layout) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start mem heap : Memory) (l : Fields) (cost : Nat) (c : TableCopy)
    (j : Nat) (m : Memory) : Prop where
  /-- The frame. -/
  kept : Kept p H L sp g depth I start mem l cost m
  /-- The routine owns the array of records. -/
  rows : GoOwned p H ⟨sp, depth, L.top⟩ I c.rows (c.width * c.size) m
  /-- The routine owns the table. -/
  table : GoOwned p H ⟨sp, depth, L.top⟩ I c.table (8 * c.size) m
  /-- The array was free at the entry. -/
  rowsFree : ∀ i, i < c.width * c.size → ¬H.live mem (c.rows + word i)
  /-- The table was free at the entry. -/
  tableFree : ∀ i, i < 8 * c.size → ¬H.live mem (c.table + word i)
  /-- The two do not overlap. -/
  gap : DisjointRead c.rows (c.width * c.size) c.table (8 * c.size)
  /-- The originals are inputs of the routine. -/
  src : ∀ q, q < c.size → Source p H ⟨sp, depth, L.top⟩ mem (c.src q) c.width
  /-- The visited records are copies. -/
  done : c.Done heap j m

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g : Word} {depth cost j : Nat}
  {I : Word → Prop} {start mem heap m mid : Memory} {l : Fields} {c : TableCopy}

/-- The arrays do not overlap, and the originals lie outside them. -/
theorem Copying.apart (h : Copying p H L sp g depth I start mem heap l cost c j m) : c.Apart where
  rows := by have := h.rows.read.1; omega
  table := by have := h.table.read.1; omega
  gap := h.gap
  src q lt r inside := by
    have used := (h.src q lt).2.1.mono fun _ s => s.live
    simp only [TableCopy.writes, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact GoHeap.free_apart h.rowsFree used
    exact GoHeap.free_apart h.tableFree used

/-- A write to the array of records. -/
theorem Copying.fill (h : Copying p H L sp g depth I start mem heap l cost c j m)
    (writes : Changes [(c.rows, c.width * c.size)] m mid) :
    Kept p H L sp g depth I start mem l cost mid ∧
      GoOwned p H ⟨sp, depth, L.top⟩ I c.rows (c.width * c.size) mid ∧
      GoOwned p H ⟨sp, depth, L.top⟩ I c.table (8 * c.size) mid := by
  have grown := (h.rows.own (C := writerAssert) (List.mem_singleton_self _) writes).grown
  exact ⟨h.kept.object h.rows h.rowsFree writes, h.rows.after grown, h.table.after grown⟩

/-- One turn of the loop. -/
theorem Copying.step (h : Copying p H L sp g depth I start mem heap l cost c j m)
    (lt : j < c.size) (writes : Changes [(c.row j, c.width)] m mid)
    (copied : ∀ b < c.width, mid (c.row j + word b) = m (c.src j + word b)) :
    Copying p H L sp g depth I start mem heap l cost c (j + 1)
      (storeLE 8 mid (c.slot j) (c.row j)) := by
  have apart := h.apart
  have all : Changes [(c.rows, c.width * c.size)] m mid := fun x off =>
    writes x fun r inside => by
      obtain rfl := List.mem_singleton.mp inside
      exact Spend.row_inside apart.rows lt (off _ (List.mem_singleton_self _))
  obtain ⟨kept, rows, table⟩ := h.fill all
  have put : Changes [(c.table, 8 * c.size)] mid (storeLE 8 mid (c.slot j) (c.row j)) :=
    .store (off := 8 * j) (List.mem_singleton_self _) (by omega) rfl _ _
  have grown := (table.own (C := writerAssert) (List.mem_singleton_self _) put).grown
  exact { h with
    kept := kept.object table h.tableFree put
    rows := rows.after grown
    table := table.after grown
    done := h.done.step apart lt writes copied }

/-- The finished array holds copies of the records at the entry. -/
theorem Copying.copied (h : Copying p H L sp g depth I start mem heap l cost c c.size m)
    (first : Kept p H L sp g depth I start mem l cost heap) : c.Copied mem m where
  bytes q hq b hb := (h.done.bytes q hq b hb).trans (first.same (h.src q hq) b hb)
  slots := h.done.slots

end BtcLean.Impl.ISA.X86.Clone
