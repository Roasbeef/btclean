import BtcLean.Impl.ISA.RV64.CloneCopied

/-!
  # The array of copied outputs in RV64 shallowCopyTx

  Checked claims:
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

/-- The state at the start of the second loop. -/
structure OutputStart (p : Permissions) (H : GoHeap) (c : Call) (s : State) (x : Spend.CopyBlocks)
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
  inputs : (inputs c s.mem x.inRow x.ins).Copied s.mem t.mem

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
      simp only [Spend.CopyBlocks.ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ins
      · exact outs
      · exact rows
      exact last
    apart := by
      simp only [Spend.CopyBlocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true,
        List.Pairwise.nil, and_true]
      exact ⟨⟨h.apart.1, h.apart.2.1, insApart⟩, ⟨h.apart.2.2, outsApart⟩, rowsApart⟩
    inputs := copied }⟩)

end BtcLean.Impl.ISA.RV64.Clone
