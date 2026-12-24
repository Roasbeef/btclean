import BtcLean.Impl.ISA.RV64.CloneTables
import BtcLean.Impl.ISA.RV64.ExecuteCloneActive
import BtcLean.Impl.ISA.RV64.ExecuteCloneByte
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputCopy
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputPut
import BtcLean.Impl.ISA.RV64.ExecuteClonePut
import BtcLean.Impl.ISA.RV64.ExecuteCloneRecord
import BtcLean.Impl.ISA.Spend.TablePass

/-!
  # The two copy loops of RV64 shallowCopyTx

  Checked claims:
  * The first loop copies every input record and stores a pointer to each
    copy.
  * The second loop does the same for the output records.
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

private theorem Loop.fresh (loop : Loop p H c d from_ m heap) :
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

/-- What holds after some writes to the arrays. -/
structure Mid (p : Permissions) (H : GoHeap) (c : Call) (m heap out : Memory) (spent : Nat) :
    Prop where
  /-- Nothing else changed. -/
  still : Still H c spent m out
  /-- The frame is the same. -/
  same : c.Same heap out
  /-- The code and the data are in place. -/
  site : Site p H c m out
  /-- What was in use stays in use. -/
  live : ∀ x, H.live heap x → H.live out x

/-- Writes to the arrays keep everything that the loop reads. -/
theorem Loop.mid (loop : Loop p H c d from_ s.mem heap) (entry : Entry p H c s)
    (still : Still H c spent s.mem heap) (writes : Changes d.writes heap out) :
    Mid p H c s.mem heap out spent := by
  have next := still.fill loop.fresh writes
  have view := H.view _ _ fun x mine => spare loop.fresh writes (H.self _ _ mine)
  exact ⟨next, fun i hi => spare loop.fresh writes (entry.area.2 i hi).live, entry.site next,
    fun x used => by rwa [view.1]⟩

/-- An aligned table can be read at each entry. -/
theorem slot_access {P : Word → Prop} {t : Word} {n : Nat} (table : Span P t (8 * n))
    (even : t.toNat % 8 = 0) (lt : j < n) : DataAccess P (t + word (8 * j)) 8 := by
  refine ⟨?_, table.field (8 * j) 8 (by omega)⟩
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The first loop at its test. -/
structure InputsAt (c : Call) (m heap : Memory) (row table : Word) (j : Nat) (t : State) :
    Prop where
  /-- Execution is at the test. -/
  pc : t.pc = btcdRV64ShallowCopyTxBase + 234
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The transaction. -/
  tx : t.regs 5 = c.tx
  /-- The next entry of the original table. -/
  next : t.regs 6 = readLE m (c.tx + 8) 8 + word (8 * j)
  /-- The number of inputs, and the length of the new array. -/
  size : t.regs 7 = word (count m (c.tx + 8)) ∧ t.regs 8 = word (count m (c.tx + 8))
  /-- The counter. -/
  cursor : t.regs 9 = word j
  /-- The new array. -/
  rows : t.regs 10 = row
  /-- The visited records are copied. -/
  done : (inputs c m row table).Done heap j t.mem

/-- The second loop at its test. -/
structure OutputsAt (c : Call) (m heap : Memory) (row table : Word) (j : Nat) (t : State) :
    Prop where
  /-- Execution is at the test. -/
  pc : t.pc = btcdRV64ShallowCopyTxBase + 502
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The number of outputs, and the length of the new array. -/
  size : t.regs 5 = word (count m (c.tx + 32)) ∧ t.regs 7 = word (count m (c.tx + 32))
  /-- The next entry of the original table. -/
  next : t.regs 6 = readLE m (c.tx + 32) 8 + word (8 * j)
  /-- The counter. -/
  cursor : t.regs 8 = word j
  /-- The new array. -/
  rows : t.regs 10 = row
  /-- The visited records are copied. -/
  done : (outputs c m row table).Done heap j t.mem

private theorem advance_slot (base : Word) :
    base + word (8 * j) + 8 = base + word (8 * (j + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, word, word, BitVec.ofNat_add]
  rfl

private theorem next_index : word j + 1 = word (j + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

private theorem small_word (lt : j < 2 ^ 64) : (word j).toNat = j := Nat.mod_eq_of_lt lt

private theorem shift_eight : word j <<< 3 = word (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem shift_row : word j <<< 5 = word (32 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem times_row : 96 * word j = word (96 * j) := by
  rw [show (96 : Word) = BitVec.ofNat 64 96 from rfl, word, word, ← BitVec.ofNat_mul]

/-- One step of the first loop. -/
private theorem InputsAt.step (at_ : InputsAt c s.mem heap row table j t)
    (loop : Loop p H c (inputs c s.mem row table) (readLE s.mem (c.tx + 8) 8) s.mem heap)
    (enter : Entry p H c s) (still : Still H c spent s.mem heap) (saved : Saved c heap)
    (head : Header c table b s.mem heap) (lt : j < count s.mem (c.tx + 8)) :
    ∃ u, CheckedTrace p t u ∧ InputsAt c s.mem heap row table (j + 1) u := by
  have few := enter.counts.1
  have apart := loop.gap
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ texts := .head _
  have text := (enter.code _ main).1
  have flag : DataAccess p.readable btcdRV64Barrier 4 :=
    ⟨by decide, enter.barrier.1.mono fun _ h => h.read⟩
  have now := loop.mid enter still at_.done.writes
  have source := loop.src j lt
  have lead := loop.lead j lt
  have width : 8 * j + 8 ≤ 8 * count s.mem (c.tx + 8) := by omega
  have from_ : readLE t.mem (t.regs 6) 8 = entry s.mem (c.tx + 8) j := by
    rw [at_.next]
    exact (now.still.read (loop.origin.field (8 * j) 8 width)).trans lead
  have readable : Span p.readable (entry s.mem (c.tx + 8) j) 96 := source.mono fun _ h => h.read
  obtain ⟨u, test, upc, usp, ug, u6, u7, u8, u9, u10, u11, u12, umem⟩ :=
    cloneActive (r := t.regs) (now.site.code _ main) text
      (by rw [at_.cursor, at_.size.1, word_signed (by omega), word_signed (by omega)]
          exact_mod_cast lt)
      (by rw [at_.cursor, at_.size.2, small_word (by omega), small_word (by omega)]; exact lt)
      (by rw [at_.next]; exact slot_access (loop.origin.mono fun _ h => h.read) loop.lined lt)
      (by rw [from_]; exact ⟨Nat.mod_one _, by simpa using readable.field 0 1 (by decide)⟩)
      flag now.site.barrier
  rw [← at_.pc] at test
  have dst : u.regs 11 = (inputs c s.mem row table).row j := by
    rw [u11, at_.rows, at_.cursor, times_row]
    rfl
  have inside : 96 * j + 96 ≤ 96 * count s.mem (c.tx + 8) := by omega
  have rowWrite : Span p.writable ((inputs c s.mem row table).row j) 96 :=
    loop.rows.write.field (96 * j) 96 inside
  have rowLined : ((inputs c s.mem row table).row j).toNat % 8 = 0 := by
    have even := loop.rows.lined
    change (row + word (96 * j)).toNat % 8 = 0
    change row.toNat % 8 = 0 at even
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨v, move, vpc, vsp, vg, v6, v7, v8, v9, v10, v11, vmem⟩ := cloneRecord (r := u.regs)
    (m := u.mem) (by rw [umem]; exact now.site.code _ main) text
    (Deletion.codeApart rowWrite text.2) readable rowWrite (loop.srcLined j lt) rowLined
    (u12.trans from_) dst
  rw [← upc] at move
  have writes : Changes [((inputs c s.mem row table).row j, 96)] t.mem v.mem := by
    rw [vmem, umem]
    exact Changes.framed (copyVerifier_span _ _ _ 12 12 le_rfl (by decide))
      (List.mem_singleton_self _)
  have copied : ∀ q < 96, v.mem ((inputs c s.mem row table).row j + word q) =
      t.mem (entry s.mem (c.tx + 8) j + word q) := by
    intro q hq
    rw [vmem, umem]
    exact copiedByte (by decide)
      ((apart.src j lt _ List.mem_cons_self).storeField (96 * j) 96 inside) hq
  have all := at_.done.writes.trans fun x off => writes x (TableCopy.row_in apart.rows lt off)
  have mid := loop.mid enter still all
  have index : v.regs 9 = word j := v9.trans (u9.trans at_.cursor)
  have header := head.after mid.same
  have slot : v.regs 9 <<< 3 + readLE v.mem (c.sp + 144) 8 = (inputs c s.mem row table).slot j := by
    rw [index, shift_eight, header.ins, BitVec.add_comm]
    rfl
  obtain ⟨w, put, wpc, wsp, wg, w5, w6, w7, w8, w9, w10, wmem⟩ := clonePut (r := v.regs)
    (m := v.mem) (mid.site.code _ main) text (vsp.trans (usp.trans at_.stack)) enter.read
    enter.aligned (by
      rw [index, header.numIn, small_word (by omega), small_word (by omega)]
      exact lt)
    flag mid.site.barrier slot (slot_access loop.table.write loop.table.lined lt)
    (Deletion.codeApart (loop.table.write.field (8 * j) 8 (by
      change 8 * j + 8 ≤ 8 * count s.mem (c.tx + 8)
      omega)) text.2)
  rw [← vpc] at put
  rw [v11] at wmem
  have done := at_.done.step apart lt writes copied
  rw [← wmem] at done
  have last := loop.mid enter still done.writes
  exact ⟨w, test.trans (move.trans put), {
    pc := wpc
    stack := wsp
    thread := wg.trans (vg.trans (ug.trans at_.thread))
    tx := w5.trans (saved.after last.same).tx
    next := by rw [w6, v6, u6, at_.next, advance_slot]
    size := ⟨w7.trans (v7.trans (u7.trans at_.size.1)), w8.trans (v8.trans (u8.trans at_.size.2))⟩
    cursor := by rw [w9, index, next_index]
    rows := w10.trans (v10.trans (u10.trans at_.rows))
    done := done }⟩

/-- The first loop copies every input. -/
theorem InputsAt.run (at_ : InputsAt c s.mem heap row table 0 t)
    (loop : Loop p H c (inputs c s.mem row table) (readLE s.mem (c.tx + 8) 8) s.mem heap)
    (enter : Entry p H c s) (still : Still H c spent s.mem heap) (saved : Saved c heap)
    (head : Header c table b s.mem heap) :
    CheckedArrives p t (InputsAt c s.mem heap row table (count s.mem (c.tx + 8))) :=
  Core.Copy.run (rel := CheckedStep p) (InputsAt c s.mem heap row table) t at_
    fun _ lt _ now => now.step loop enter still saved head lt

/-- One step of the second loop. -/
private theorem OutputsAt.step (at_ : OutputsAt c s.mem heap row table j t)
    (loop : Loop p H c (outputs c s.mem row table) (readLE s.mem (c.tx + 32) 8) s.mem heap)
    (enter : Entry p H c s) (still : Still H c spent s.mem heap)
    (head : Header c a table s.mem heap) (lt : j < count s.mem (c.tx + 32)) :
    ∃ u, CheckedTrace p t u ∧ OutputsAt c s.mem heap row table (j + 1) u := by
  have few := enter.counts.2
  have apart := loop.gap
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ texts := .head _
  have text := (enter.code _ main).1
  have flag : DataAccess p.readable btcdRV64Barrier 4 :=
    ⟨by decide, enter.barrier.1.mono fun _ h => h.read⟩
  have now := loop.mid enter still at_.done.writes
  have source := loop.src j lt
  have width : 8 * j + 8 ≤ 8 * count s.mem (c.tx + 32) := by omega
  have from_ : readLE t.mem (t.regs 6) 8 = entry s.mem (c.tx + 32) j := by
    rw [at_.next]
    exact (now.still.read (loop.origin.field (8 * j) 8 width)).trans (loop.lead j lt)
  have readable : Span p.readable (entry s.mem (c.tx + 32) j) 32 := source.mono fun _ h => h.read
  have dst : t.regs 8 <<< 5 + t.regs 10 = (outputs c s.mem row table).row j := by
    rw [at_.rows, at_.cursor, shift_row, BitVec.add_comm]
    rfl
  have inside : 32 * j + 32 ≤ 32 * count s.mem (c.tx + 32) := by omega
  have rowWrite : Span p.writable ((outputs c s.mem row table).row j) 32 :=
    loop.rows.write.field (32 * j) 32 inside
  have rowLined : ((outputs c s.mem row table).row j).toNat % 8 = 0 := by
    have even := loop.rows.lined
    change (row + word (32 * j)).toNat % 8 = 0
    change row.toNat % 8 = 0 at even
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have flagApart := loop.rows.clear (enter.barrier.1.mono fun _ h => h.safe.live)
  obtain ⟨v, move, vpc, vsp, vg, v5, v6, v7, v8, v10, v18, vmem⟩ := cloneOutputCopy (r := t.regs)
    (now.site.code _ main) text
    (by rw [at_.cursor, at_.size.1, word_signed (by omega), word_signed (by omega)]
        exact_mod_cast lt)
    (by rw [at_.cursor, at_.size.2, small_word (by omega), small_word (by omega)]; exact lt)
    (by rw [at_.next]; exact slot_access (loop.origin.mono fun _ h => h.read) loop.lined lt)
    from_ dst readable rowWrite (loop.srcLined j lt) rowLined flag now.site.barrier
    (flagApart.storeField (32 * j) 32 inside) (Deletion.codeApart rowWrite text.2)
  rw [← at_.pc] at move
  have writes : Changes [((outputs c s.mem row table).row j, 32)] t.mem v.mem := by
    rw [vmem]
    exact Changes.framed Spend.TxCopy.outputWrites_frame (List.mem_singleton_self _)
  have copied : ∀ q < 32, v.mem ((outputs c s.mem row table).row j + word q) =
      t.mem (entry s.mem (c.tx + 32) j + word q) := by
    intro q hq
    rw [vmem]
    exact Spend.TxCopy.outputWrites_byte hq
  have all := at_.done.writes.trans fun x off => writes x (TableCopy.row_in apart.rows lt off)
  have mid := loop.mid enter still all
  have index : v.regs 8 = word j := v8.trans at_.cursor
  have header := head.after mid.same
  have slot : v.regs 8 <<< 3 + readLE v.mem (c.sp + 168) 8 =
      (outputs c s.mem row table).slot j := by
    rw [index, shift_eight, header.outs, BitVec.add_comm]
    rfl
  obtain ⟨w, put, wpc, wsp, wg, w5, w6, w7, w8, w10, wmem⟩ := cloneOutputPut (r := v.regs)
    (m := v.mem) (mid.site.code _ main) text (vsp.trans at_.stack) enter.read
    enter.aligned (by
      rw [index, header.numOut, small_word (by omega), small_word (by omega)]
      exact lt)
    flag mid.site.barrier slot (slot_access loop.table.write loop.table.lined lt)
    (Deletion.codeApart (loop.table.write.field (8 * j) 8 (by
      change 8 * j + 8 ≤ 8 * count s.mem (c.tx + 32)
      omega)) text.2)
  rw [← vpc] at put
  rw [v18] at wmem
  have done := at_.done.step apart lt writes copied
  rw [← wmem] at done
  exact ⟨w, move.trans put, {
    pc := wpc
    stack := wsp
    thread := wg.trans (vg.trans at_.thread)
    size := ⟨w5.trans (v5.trans at_.size.1), w7.trans (v7.trans at_.size.2)⟩
    next := by rw [w6, v6, at_.next, advance_slot]
    cursor := by rw [w8, index, next_index]
    rows := w10.trans (v10.trans at_.rows)
    done := done }⟩

/-- The second loop copies every output. -/
theorem OutputsAt.run (at_ : OutputsAt c s.mem heap row table 0 t)
    (loop : Loop p H c (outputs c s.mem row table) (readLE s.mem (c.tx + 32) 8) s.mem heap)
    (enter : Entry p H c s) (still : Still H c spent s.mem heap)
    (head : Header c a table s.mem heap) :
    CheckedArrives p t (OutputsAt c s.mem heap row table (count s.mem (c.tx + 32))) :=
  Core.Copy.run (rel := CheckedStep p) (OutputsAt c s.mem heap row table) t at_
    fun _ lt _ now => now.step loop enter still head lt

end BtcLean.Impl.ISA.RV64.Clone
