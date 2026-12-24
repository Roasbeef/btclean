import BtcLean.Impl.ISA.RV64.CloneLoops
import BtcLean.Impl.ISA.RV64.ExecuteCloneAfter
import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop
import BtcLean.Impl.ISA.RV64.ExecuteCloneRows
import BtcLean.Impl.ISA.RV64.ExecuteCloneTestRows

/-!
  # The array of copied inputs in RV64 shallowCopyTx

  Checked claims:
  * The third allocation has room for all input records.
  * The first loop starts at its first record.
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

end BtcLean.Impl.ISA.RV64.Clone
