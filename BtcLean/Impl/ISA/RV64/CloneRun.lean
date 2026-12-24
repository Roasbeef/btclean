import BtcLean.Impl.ISA.RV64.CloneRecords
import BtcLean.Impl.ISA.RV64.ExecuteCloneDeliver
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputDone

/-!
  # The return of RV64 shallowCopyTx

  Checked claims:
  * The routine returns the header of the copy in registers to any caller.
  * Every run from the entry returns a copy of all input and output records,
    in four new blocks. Bytes that were in use stay the same.
  * This discharges the copy contract that calcSignatureHash relies on.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k j : Nat} {a b back sp : Word} {r : Nat → Word} {s t : State} {x : Spend.CopyBlocks}

/-- The return loads the eight fields and goes to the saved link. -/
theorem deliverExit (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (top : r 2 = sp) (read : Span p.readable sp 248) (align : sp.toNat % 8 = 0)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64ShallowCopyTxBase + 700, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 232 ∧
      t.regs 27 = r 27 ∧
      t.regs 10 = ((readLE m (sp + 72) 4).truncate 32).signExtend 64 ∧
      t.regs 11 = readLE m (sp + 80) 8 ∧
      t.regs 12 = readLE m (sp + 88) 8 ∧ t.regs 13 = readLE m (sp + 96) 8 ∧
      t.regs 14 = readLE m (sp + 104) 8 ∧ t.regs 15 = readLE m (sp + 112) 8 ∧
      t.regs 16 = readLE m (sp + 120) 8 ∧ t.regs 17 = readLE m (sp + 128) 4 ∧
      t.mem = m) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ShallowCopyTxBase
      btcdRV64ShallowCopyTx.size) := Need.some.mpr ex
  rv_block mapped
  simp only [top, link]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨align, ?_⟩, even, ?_⟩
  iterate 8 exact Spend.rvSlot read align (by decide) (by decide) (by decide)
  · simpa using read.field 0 8 (by decide)
  simp

/-- The surroundings of the second loop. -/
theorem OutputStart.loop (h : OutputStart p H c s x t) (enter : Entry p H c s) :
    Loop p H c (outputs c s.mem x.outRow x.outs) (readLE s.mem (c.tx + 32) 8) s.mem t.mem where
  rows := h.blocks _ (.tail _ (.tail _ (.tail _ (.head _))))
  table := h.blocks _ (.tail _ (.head _))
  apart := by
    have all := h.apart
    simp only [Spend.CopyBlocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at all
    exact all.2.1.2.flip
  origin := enter.tx.outs
  lined := enter.lined.outs
  lead _ _ := rfl
  src := enter.tx.output
  srcLined := enter.lined.output

/-- What holds once the header lies in the return area. -/
structure Ending (H : GoHeap) (c : Call) (x : Spend.CopyBlocks) (m heap out : Memory)
    (spent : Nat) : Prop where
  /-- All blocks were taken from the heap. -/
  still : Still H c spent m out
  /-- Only the frame changed. -/
  writes : Changes c.frame heap out
  /-- The return link. -/
  link : readLE out c.sp 8 = c.back
  /-- The version. -/
  version : (readLE out (c.sp + 72) 4).truncate 32 = (readLE m c.tx 8).truncate 32
  /-- The input slice. -/
  ins : readLE out (c.sp + 80) 8 = x.ins ∧
    readLE out (c.sp + 88) 8 = word (count m (c.tx + 8)) ∧
    readLE out (c.sp + 96) 8 = word (count m (c.tx + 8))
  /-- The output slice. -/
  outs : readLE out (c.sp + 104) 8 = x.outs ∧
    readLE out (c.sp + 112) 8 = word (count m (c.tx + 32)) ∧
    readLE out (c.sp + 120) 8 = word (count m (c.tx + 32))
  /-- The lock time. -/
  lockTime : (readLE out (c.sp + 128) 4).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32

/-- The copy of the header leaves all other bytes alone. -/
private theorem ending (enter : Entry p H c s) (still : Still H c spent s.mem heap)
    (saved : Saved c heap) (head : Header c x.ins x.outs s.mem heap)
    (eq : out = copyVerifier heap (c.sp + 136) (c.sp + 72) 8) :
    Ending H c x s.mem heap out spent := by
  have framed : Scan.Framed heap out (c.sp + 72) 64 :=
    eq ▸ copyVerifier_span _ _ _ 8 8 le_rfl (by decide)
  have writes : Changes c.frame heap out :=
    Changes.framed (fun _ _ gap => framed _ _ (gap.storeField 72 64 (by decide))) (.head _)
  have gap : DisjointRead (c.sp + 72) (8 * 8) (c.sp + 136) (8 * 8) := by
    intro i hi
    have base := c.sp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  have slot (i : Nat) (hi : i < 8) : readLE out (c.sp + 72 + word (8 * i)) 8 =
      readLE heap (c.sp + 136 + word (8 * i)) 8 :=
    eq ▸ copyVerifier_slot heap 8 (by decide) gap i hi
  simp only [word, BitVec.add_assoc] at slot
  exact {
    still := still.stack enter.records writes
    writes := writes
    link := (framed _ _ fun i hi => by
      have base := c.sp.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega).trans saved.link
    version := (low_four _ _).trans ((congrArg _ (slot 0 (by decide))).trans
      ((low_four _ _).symm.trans head.version))
    ins := ⟨(slot 1 (by decide)).trans head.ins, (slot 2 (by decide)).trans head.numIn,
      (slot 3 (by decide)).trans head.capIn⟩
    outs := ⟨(slot 4 (by decide)).trans head.outs, (slot 5 (by decide)).trans head.numOut,
      (slot 6 (by decide)).trans head.capOut⟩
    lockTime := (low_four _ _).trans ((congrArg _ (slot 7 (by decide))).trans
      ((low_four _ _).symm.trans head.lockTime)) }

/-- Sign extension keeps the low word. -/
private theorem low_word (v : BitVec 32) : (v.signExtend 64).truncate 32 = v := by bv_decide

/-- From the second loop to the return. -/
theorem OutputStart.finish (h : OutputStart p H c s x t) (enter : Entry p H c s) :
    Served p lib (Reply p H c s.mem x) t := by
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ texts := .head _
  have text := (enter.code _ main).1
  have safe := Deletion.codeApart enter.write text.2
  have loop := h.loop enter
  have pairs := h.apart
  simp only [Spend.CopyBlocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at pairs
  refine Served.block (h.start.run loop enter h.still h.head) fun u at_ => ?_
  have mid := loop.mid enter h.still at_.done.writes
  have copied := loop.copied h.still at_.done
  have inTable := h.blocks _ (.head _)
  have inRows := h.blocks _ (.tail _ (.tail _ (.head _)))
  have others {a : Word} {n : Nat}
      (first : DisjointRead x.outRow (32 * count s.mem (c.tx + 32)) a n)
      (second : DisjointRead x.outs (8 * count s.mem (c.tx + 32)) a n) :
      ∀ i < n, u.mem (a + word i) = t.mem (a + word i) := by
    refine fun i hi => at_.done.writes.byte (a := a) (n := n) (fun r mem => ?_) hi
    simp only [TableCopy.writes, outputs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact first
    exact second
  have kept := h.inputs.after (others pairs.2.2.1.flip pairs.2.1.1)
    (others pairs.1.2.2.flip pairs.1.1.flip)
  have final := h.saved.after mid.same
  have head := h.head.after mid.same
  have request := cloneOutputDone (r := u.regs) (mid.site.code _ main) text
    (at_.cursor.trans at_.size.1.symm)
  rw [← at_.pc] at request
  refine Served.block request fun v ⟨vpc, vregs, vmem⟩ => ?_
  have lined := enter.aligned
  have deliver := cloneDeliver (r := v.regs) (sp := c.sp)
    ((congrArg (Mapped _ _) vmem).mpr (mid.site.code _ main)) text
    ((congrFun vregs 2).trans at_.stack)
    (safe.storeField 72 64 (by decide)) (enter.read.field 136 64 (by decide))
    (enter.write.field 72 64 (by decide)) (by bv_omega) (by bv_omega)
  rw [← vpc] at deliver
  refine Served.block deliver fun w ⟨wpc, wsp, wg, wmem⟩ => ?_
  rw [vmem] at wmem
  have ends := ending enter mid.still final head wmem
  have ready (r : Word × Nat) (mem : r ∈ x.ranges (count s.mem (c.tx + 8))
      (count s.mem (c.tx + 32))) : Block p H s.mem u.mem r.1 r.2 := (h.blocks r mem).after mid.live
  have live := (Still.stack .start enter.records ends.writes).grown.live
  have done := copied.after
    ((ready _ (.tail _ (.tail _ (.tail _ (.head _))))).frame enter ends.writes)
    ((ready _ (.tail _ (.head _))).frame enter ends.writes)
  have kept := kept.after ((ready _ (.tail _ (.tail _ (.head _)))).frame enter ends.writes)
    ((ready _ (.head _)).frame enter ends.writes)
  have ret := deliverExit (r := w.regs) ((enter.site ends.still).code _ main) text wsp enter.read
    enter.aligned ends.link enter.even
  rw [← wpc] at ret
  obtain ⟨_, v, path, _, jump, zpc, zsp, zg, z10, z11, z12, z13, z14, z15, z16, z17, zmem⟩ := ret
  rw [← zmem] at done kept live
  exact .code (path.tail jump) (.done {
    pc := zpc
    stack := zsp
    thread := zg.trans (wg.trans ((congrFun vregs 27).trans at_.thread))
    version := by rw [z10]; exact (low_word _).trans ends.version
    ins := ⟨z11.trans ends.ins.1, z12.trans ends.ins.2.1, z13.trans ends.ins.2.2⟩
    outs := ⟨z14.trans ends.outs.1, z15.trans ends.outs.2.1, z16.trans ends.outs.2.2⟩
    lockTime := (congrArg _ z17).trans ends.lockTime
    inSlot := kept.slots
    outSlot := done.slots
    input := kept.bytes
    output := done.bytes
    read r mem := (ready r mem).read
    write r mem := (ready r mem).write
    lined r mem := (ready r mem).lined
    fresh r mem := (ready r mem).fresh
    live r mem i hi := live _ ((ready r mem).live i hi)
    apart := h.apart
    grown := zmem ▸ ends.still.grown
    kept := zmem ▸ ends.still.kept })

/-- The routine meets the copy contract over any library whose makeslice meets
its own contract. -/
theorem copies (make : MakesTables p lib H) : Copies p lib H := by
  intro c s enter
  refine (enter.tabled make).bind fun t ⟨a, b, tabled⟩ => ?_
  refine (tabled.inputStart enter make).bind fun u ⟨row, start⟩ => ?_
  refine (start.outputStart enter make).bind fun v ⟨x, second⟩ => ?_
  exact (second.finish enter).mono fun w reply => ⟨x, reply⟩

end BtcLean.Impl.ISA.RV64.Clone
