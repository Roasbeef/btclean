import BtcLean.Impl.ISA.RV64.CloneLoops
import BtcLean.Impl.ISA.RV64.ExecuteCloneAfter
import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop
import BtcLean.Impl.ISA.RV64.ExecuteCloneRows
import BtcLean.Impl.ISA.RV64.ExecuteCloneTestRows

/-!
  # The two record arrays of RV64 shallowCopyTx

  Checked claims:
  * The third allocation has room for all input records, and the first loop
    starts at its first record.
  * The fourth allocation has room for all output records, and the second loop
    starts at its first record.
  * The copied inputs stay in place while the outputs are copied.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k j : Nat} {a b x row : Word} {s t : State} {d : TableCopy}

/-- A block lies among the bytes that an allocation leaves alone. -/
theorem Block.safe (block : Block p H s.mem heap a n) (enter : Entry p H c s) :
    ∀ i < n, H.Safe c.sp heap (a + word i) := fun i hi =>
  GoHeap.fresh_safe enter.whole (block.fresh i hi) (block.live i hi)

/-- A write to the frame leaves a block alone. -/
theorem Block.frame (block : Block p H s.mem heap a n) (enter : Entry p H c s)
    (writes : Changes c.frame heap out) : ∀ i < n, out (a + word i) = heap (a + word i) := by
  have gap := block.clear (enter.area.mono fun _ safe => safe.live)
  refine fun i hi => writes.byte (a := a) (n := n) (fun r mem => ?_) hi
  simp only [Call.frame, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact fun i hi => (by omega : 232 ≤ 248).trans (gap.flip i hi)
  exact gap.flip.storeField 240 8 (by decide)

/-- The state at the start of the first loop. -/
structure InputStart (p : Permissions) (H : GoHeap) (c : Call) (s : State) (a b row : Word)
    (t : State) : Prop where
  /-- The loop is at its test. -/
  start : InputsAt c s.mem t.mem row a 0 t
  /-- The saved words. -/
  saved : Saved c t.mem
  /-- The header. -/
  head : Header c a b s.mem t.mem
  /-- Three blocks were taken from the heap. -/
  still : Still H c (H.charge (8 * count s.mem (c.tx + 8)) +
      H.charge (8 * count s.mem (c.tx + 32)) + H.charge (96 * count s.mem (c.tx + 8))) s.mem t.mem
  /-- The input table. -/
  ins : Block p H s.mem t.mem a (8 * count s.mem (c.tx + 8))
  /-- The output table. -/
  outs : Block p H s.mem t.mem b (8 * count s.mem (c.tx + 32))
  /-- The input records. -/
  rows : Block p H s.mem t.mem row (96 * count s.mem (c.tx + 8))
  /-- No two of them overlap. -/
  apart : DisjointRead a (8 * count s.mem (c.tx + 8)) b (8 * count s.mem (c.tx + 32)) ∧
    DisjointRead a (8 * count s.mem (c.tx + 8)) row (96 * count s.mem (c.tx + 8)) ∧
    DisjointRead b (8 * count s.mem (c.tx + 32)) row (96 * count s.mem (c.tx + 8))

/-- A length of the transaction at a later point. -/
theorem Entry.length (enter : Entry p H c s) (still : Still H c spent s.mem heap) :
    readLE heap (c.tx + 16) 8 = word (count s.mem (c.tx + 8)) ∧
      readLE heap (c.tx + 40) 8 = word (count s.mem (c.tx + 32)) := by
  constructor <;> rw [count_word, BitVec.add_assoc]
  · exact still.read (enter.tx.header.field 16 8 (by decide))
  exact still.read (enter.tx.header.field 40 8 (by decide))

/-- A slot of the frame does not overlap a transaction field. -/
theorem Entry.slot_field (enter : Entry p H c s) {off n k w : Nat} (low : off + n ≤ 248)
    (high : k + w ≤ 64) :
    DisjointRead (c.sp + BitVec.ofNat 64 off) n (c.tx + BitVec.ofNat 64 k) w := by
  have away : DisjointRead c.sp 248 (c.tx + BitVec.ofNat 64 k) w := fun i hi =>
    ((enter.tx.header.field k w high).2 i hi).away
  exact away.storeField off n low

/-- The third allocation. -/
theorem Tabled.inputStart (tabled : Tabled p H c s.mem a b t) (enter : Entry p H c s)
    (make : MakesTables p lib H) :
    Served p lib (fun t => ∃ row, InputStart p H c s a b row t) t := by
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ texts := .head _
  have text := (enter.code _ main).1
  have safe := Deletion.codeApart enter.write text.2
  have few := enter.counts
  have room := enter.room
  unfold cost at room
  have still := tabled.still
  have site := enter.site still
  have request := cloneRows (r := t.regs) (site.code _ main) text safe enter.write
    (by rw [tabled.tx]; exact enter.field (off := 16) (by decide) (by decide) (.inl rfl))
    enter.aligned tabled.stack
  rw [← tabled.pc, tabled.tx, (enter.length still).1] at request
  refine Served.block request fun u ⟨upc, link, usp, ug, kind, len, cap, umem⟩ => ?_
  have writes : Changes c.frame t.mem u.mem := by
    rw [umem]
    exact frame_store (off := 40) (n := 8) (by decide) _ _
  have live := (Still.stack .start enter.records writes).grown.live
  have ins := tabled.ins.after live
  have outs := tabled.outs.after live
  have still := still.stack enter.records writes
  have saved : Saved c u.mem := by
    rw [umem]
    exact tabled.saved.store (off := 40) (by decide) (by decide) _
  have head : Header c a b s.mem u.mem := by
    rw [umem]
    exact tabled.head.store (off := 40) (by decide) (by decide) _
  have size : readLE u.mem (c.sp + 40) 8 = word (count s.mem (c.tx + 8)) := by
    rw [umem]
    exact Scan.read_eight _ _ _
  refine enter.table make still (e := ⟨btcdRV64TxInTypeBase, btcdRV64TxInType, 96⟩)
    (n := count s.mem (c.tx + 8)) (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) upc
    link (by decide) usp kind ⟨len, cap⟩ (by omega) (by simp only; omega)
    fun v vpc vsp vg reply lined next same => ?_
  simp only at reply next
  have rows := Block.new still reply lined
  have insApart := ins.apart reply
  have outsApart := outs.apart reply
  have ins := ins.after reply.grown.live
  have outs := outs.after reply.grown.live
  have saved := saved.after same
  have head := head.after same
  have size := (same.keep (off := 40) (by decide)).trans size
  have site := enter.site next
  obtain ⟨w, load, wpc, wsp, wg, w5, w6, w7, w8, w9, w10, wmem⟩ := cloneLoop (r := v.regs)
    (site.code _ main) text safe enter.write enter.read enter.aligned vsp saved.tx
    (enter.field (off := 8) (by decide) (by decide) (.inl rfl))
    (enter.field (off := 16) (by decide) (by decide) (.inl rfl))
    (enter.slot_field (by decide) (by decide)) (enter.slot_field (by decide) (by decide))
  rw [← vpc] at load
  rw [(enter.length next).1] at w7 wmem
  have writes : Changes c.frame v.mem w.mem := by
    rw [wmem]
    exact (frame_store (off := 224) (n := 8) (by decide) _ _).trans
      (frame_store (off := 64) (n := 8) (by decide) _ _)
  have live := (Still.stack .start enter.records writes).grown.live
  refine .code load (.done ⟨v.regs 10, {
    start := {
      pc := wpc
      stack := wsp
      thread := wg.trans (vg.trans (ug.trans tabled.thread))
      tx := w5
      next := (w6.trans (next.read (enter.tx.header.field 8 8 (by decide)))).trans
        (BitVec.add_zero _).symm
      size := ⟨w7, w8.trans size⟩
      cursor := w9
      rows := w10
      done := .start }
    saved := by
      rw [wmem]
      exact (saved.store (off := 224) (n := 8) (by decide) (by decide) _).store (off := 64)
        (by decide) (by decide) _
    head := by
      rw [wmem]
      exact (head.store (off := 224) (n := 8) (by decide) (by decide) _).store (off := 64)
        (by decide) (by decide) _
    still := next.stack enter.records writes
    ins := ins.after live
    outs := outs.after live
    rows := rows.after live
    apart := ⟨tabled.apart, insApart, outsApart⟩ }⟩)

/-- A finished array: every record is a copy of an original at the entry, and
every pointer leads to its record. -/
structure Copied (d : TableCopy) (m heap : Memory) : Prop where
  /-- The records. -/
  bytes : ∀ q < d.size, ∀ b < d.width, heap (d.row q + word b) = m (d.src q + word b)
  /-- The pointers. -/
  slots : ∀ q < d.size, readLE heap (d.slot q) 8 = d.row q

/-- A finished array stays finished while its bytes stay the same. -/
theorem Copied.after (copied : Copied d m heap)
    (rows : ∀ i < d.width * d.size, out (d.rows + word i) = heap (d.rows + word i))
    (table : ∀ i < 8 * d.size, out (d.table + word i) = heap (d.table + word i)) :
    Copied d m out where
  bytes q hq b hb := by
    refine Eq.trans ?_ (copied.bytes q hq b hb)
    have inside : d.width * q + b < d.width * d.size := by
      have := Nat.mul_le_mul_left d.width (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at this
      omega
    have eq := rows _ inside
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at eq
  slots q hq := by
    refine Eq.trans ?_ (copied.slots q hq)
    exact Spend.read_same table (by omega)

/-- The end of a loop is a finished array. -/
theorem Loop.copied {from_ : Word} (loop : Loop p H c d from_ m heap)
    (still : Still H c spent m heap) (done : d.Done heap d.size out) : Copied d m out where
  bytes q hq b hb := (done.bytes q hq b hb).trans (still.byte ((loop.src q hq).2 b hb))
  slots := done.slots

/-- The surroundings of the first loop. -/
theorem InputStart.loop {t : State} (h : InputStart p H c s a b row t) (enter : Entry p H c s) :
    Loop p H c (inputs c s.mem row a) (readLE s.mem (c.tx + 8) 8) s.mem t.mem where
  rows := h.rows
  table := h.ins
  apart := h.apart.2.1.flip
  origin := enter.tx.ins
  lined := enter.lined.ins
  lead _ _ := rfl
  src := enter.tx.input
  srcLined := enter.lined.input

/-- The state at the start of the second loop. -/
structure OutputStart (p : Permissions) (H : GoHeap) (c : Call) (s : State) (x : Clone.Blocks)
    (t : State) : Prop where
  /-- The loop is at its test. -/
  start : OutputsAt c s.mem t.mem x.outRow x.outs 0 t
  /-- The saved words. -/
  saved : Saved c t.mem
  /-- The header. -/
  head : Header c x.ins x.outs s.mem t.mem
  /-- All blocks were taken from the heap. -/
  still : Still H c (cost H s.mem c.tx) s.mem t.mem
  /-- The four blocks. -/
  blocks : ∀ r ∈ x.ranges (count s.mem (c.tx + 8)) (count s.mem (c.tx + 32)),
    Block p H s.mem t.mem r.1 r.2
  /-- No two of them overlap. -/
  apart : (x.ranges (count s.mem (c.tx + 8)) (count s.mem (c.tx + 32))).Pairwise
    fun a b => DisjointRead a.1 a.2 b.1 b.2
  /-- The inputs are copied. -/
  inputs : Copied (inputs c s.mem x.inRow x.ins) s.mem t.mem

/-- The fourth allocation. -/
theorem InputStart.outputStart (h : InputStart p H c s a b row t) (enter : Entry p H c s)
    (make : MakesTables p lib H) :
    Served p lib (fun t => ∃ x, OutputStart p H c s x t) t := by
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ texts := .head _
  have text := (enter.code _ main).1
  have safe := Deletion.codeApart enter.write text.2
  have few := enter.counts
  have room := enter.room
  unfold cost at room
  have loop := h.loop enter
  refine Served.block (h.start.run loop enter h.still h.saved h.head) fun u at_ => ?_
  have mid := loop.mid enter h.still at_.done.writes
  have copied := loop.copied h.still at_.done
  have saved := h.saved.after mid.same
  have head := h.head.after mid.same
  have ins := h.ins.after mid.live
  have outs := h.outs.after mid.live
  have rows := h.rows.after mid.live
  have still := mid.still
  have request := cloneAfter (r := u.regs) (mid.site.code _ main) text safe enter.write
    (by rw [at_.tx]; exact enter.field (off := 40) (by decide) (by decide) (.inl rfl))
    enter.aligned at_.stack (at_.cursor.trans at_.size.1.symm)
  rw [← at_.pc, at_.tx, (enter.length still).2] at request
  refine Served.block request fun v ⟨vpc, link, vsp, vg, kind, len, cap, vmem⟩ => ?_
  have writes : Changes c.frame u.mem v.mem := by
    rw [vmem]
    exact frame_store (off := 32) (n := 8) (by decide) _ _
  have live := (Still.stack .start enter.records writes).grown.live
  have copied := copied.after (rows.frame enter writes) (ins.frame enter writes)
  have ins := ins.after live
  have outs := outs.after live
  have rows := rows.after live
  have still := still.stack enter.records writes
  have saved : Saved c v.mem := by
    rw [vmem]
    exact saved.store (off := 32) (by decide) (by decide) _
  have head : Header c a b s.mem v.mem := by
    rw [vmem]
    exact head.store (off := 32) (by decide) (by decide) _
  have size : readLE v.mem (c.sp + 32) 8 = word (count s.mem (c.tx + 32)) := by
    rw [vmem]
    exact Scan.read_eight _ _ _
  refine enter.table make still (e := ⟨btcdRV64TxOutTypeBase, btcdRV64TxOutType, 32⟩)
    (n := count s.mem (c.tx + 32)) (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.head _)))) vpc link (by decide) vsp kind ⟨len, cap⟩ (by omega)
    (by simp only; omega) fun w wpc wsp wg reply lined next same => ?_
  simp only at reply next
  have kept := reply.kept
  rw [vsp] at kept
  have copied := copied.after (fun i hi => kept _ (rows.safe enter i hi))
    fun i hi => kept _ (ins.safe enter i hi)
  have last := Block.new still reply lined
  have insApart := ins.apart reply
  have outsApart := outs.apart reply
  have rowsApart := rows.apart reply
  have ins := ins.after reply.grown.live
  have outs := outs.after reply.grown.live
  have rows := rows.after reply.grown.live
  have saved := saved.after same
  have head := head.after same
  have size := (same.keep (off := 32) (by decide)).trans size
  have site := enter.site next
  obtain ⟨y, load, ypc, ysp, yg, y5, y6, y7, y8, y10, ymem⟩ := cloneTestRows (r := w.regs)
    (site.code _ main) text wsp enter.read enter.aligned saved.tx
    (enter.field (off := 32) (by decide) (by decide) (.inl rfl))
    (enter.field (off := 40) (by decide) (by decide) (.inl rfl))
  rw [← wpc] at load
  rw [← ymem] at copied last ins outs rows saved head size next
  refine .code load (.done ⟨⟨a, b, row, w.regs 10⟩, {
    start := {
      pc := ypc
      stack := ysp
      thread := yg.trans (wg.trans (vg.trans at_.thread))
      size := ⟨y5.trans (by rw [← ymem]; exact (enter.length next).2),
        y7.trans (by rw [← ymem]; exact size)⟩
      next := (y6.trans (by
        rw [← ymem]
        exact next.read (enter.tx.header.field 32 8 (by decide)))).trans (BitVec.add_zero _).symm
      cursor := y8
      rows := y10
      done := .start }
    saved := saved
    head := head
    still := next
    blocks := by
      intro r mem
      simp only [Blocks.ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ins
      · exact outs
      · exact rows
      exact last
    apart := by
      simp only [Blocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨h.apart.1, h.apart.2.1, insApart⟩, ⟨h.apart.2.2, outsApart⟩, rowsApart⟩
    inputs := copied }⟩)

end BtcLean.Impl.ISA.RV64.Clone
