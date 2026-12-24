import BtcLean.Impl.ISA.RV64.CloneSite
import BtcLean.Impl.ISA.RV64.ExecuteCloneClear
import BtcLean.Impl.ISA.RV64.ExecuteCloneInputs
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutput
import BtcLean.Impl.ISA.RV64.ExecuteCloneReserve
import BtcLean.Impl.ISA.RV64.ExecuteCloneStart

/-!
  # The two pointer tables of RV64 shallowCopyTx

  Checked claims:
  * The prologue saves the link and the transaction pointer.
  * The first two allocations have the numbers of inputs and outputs of the
    transaction.
  * The local header holds the version, both tables with their lengths, and
    the lock time.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k : Nat} {a b x : Word} {s t : State} {ins outs : Word}

/-- The saved words of the frame. -/
structure Saved (c : Call) (heap : Memory) : Prop where
  /-- The return link. -/
  link : readLE heap c.sp 8 = c.back
  /-- The transaction. -/
  tx : readLE heap (c.sp + 240) 8 = c.tx

/-- The local header of the copy. -/
structure Header (c : Call) (ins outs : Word) (m heap : Memory) : Prop where
  /-- The version. -/
  version : (readLE heap (c.sp + 136) 4).truncate 32 = (readLE m c.tx 8).truncate 32
  /-- The input table. -/
  ins : readLE heap (c.sp + 144) 8 = ins
  /-- The number of inputs. -/
  numIn : readLE heap (c.sp + 152) 8 = word (count m (c.tx + 8))
  /-- The capacity of the input table. -/
  capIn : readLE heap (c.sp + 160) 8 = word (count m (c.tx + 8))
  /-- The output table. -/
  outs : readLE heap (c.sp + 168) 8 = outs
  /-- The number of outputs. -/
  numOut : readLE heap (c.sp + 176) 8 = word (count m (c.tx + 32))
  /-- The capacity of the output table. -/
  capOut : readLE heap (c.sp + 184) 8 = word (count m (c.tx + 32))
  /-- The lock time. -/
  lockTime : (readLE heap (c.sp + 192) 4).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32

/-- A length word is the encoding of the length. -/
theorem count_word : word (count m a) = readLE m (a + 8) 8 := by
  rw [count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- One store in the frame. -/
theorem frame_store {off n : Nat} (fits : off + n ≤ 232) (m : Memory) (v : Word) :
    Changes c.frame m (storeLE n m (c.sp + BitVec.ofNat 64 off) v) :=
  .store (off := off) (List.mem_cons_self) fits rfl _ _

/-- One store of the argument slot. -/
theorem slot_store (m : Memory) (v : Word) :
    Changes c.frame m (storeLE 8 m (c.sp + 240) v) :=
  .store (off := 0) (.tail _ (.head _)) (by decide : 0 + 8 ≤ 8) (BitVec.add_zero _).symm _ _

/-- A store to another slot of the frame keeps a read. -/
theorem slot_apart {off n k w : Nat} (gap : off + n ≤ k ∨ k + w ≤ off) (low : off + n ≤ 248)
    (high : k + w ≤ 248) (m : Memory) (v : Word) :
    readLE (storeLE n m (c.sp + BitVec.ofNat 64 off) v) (c.sp + BitVec.ofNat 64 k) w =
      readLE m (c.sp + BitVec.ofNat 64 k) w := by
  refine (DisjointRead.atOffsets _ fun i => ?_).read_store _ _
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The saved words survive a store between them. -/
theorem Saved.store (saved : Saved c heap) {off n : Nat} (low : 8 ≤ off) (fits : off + n ≤ 240)
    (v : Word) : Saved c (storeLE n heap (c.sp + BitVec.ofNat 64 off) v) := by
  have first := slot_apart (c := c) (off := off) (n := n) (k := 0) (w := 8) (.inr (by omega))
    (by omega) (by decide) heap v
  rw [BitVec.add_zero] at first
  exact ⟨first.trans saved.link,
    (slot_apart (k := 240) (.inl fits) (by omega) (by decide) heap v).trans saved.tx⟩

/-- A read of the frame keeps its value when the frame does. -/
theorem Call.Same.keep (same : c.Same heap out) {off n : Nat} (fits : off + n ≤ 248) :
    readLE out (c.sp + BitVec.ofNat 64 off) n = readLE heap (c.sp + BitVec.ofNat 64 off) n := by
  have eq := Spend.read_same (a := c.sp + BitVec.ofNat 64 off) (heap := out) (m := heap)
    (size := n) (off := 0) (count := n) (fun b hb => by
      rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
      exact same (off + b) (by omega)) (by omega)
  simpa [word] using eq

/-- The saved words survive when the frame does. -/
theorem Saved.after (saved : Saved c heap) (same : c.Same heap out) : Saved c out := by
  have first := same.keep (off := 0) (n := 8) (by decide)
  rw [BitVec.add_zero] at first
  exact ⟨first.trans saved.link, (same.keep (by decide)).trans saved.tx⟩

/-- The local header survives when the frame does. -/
theorem Header.after (head : Header c a b m heap) (same : c.Same heap out) :
    Header c a b m out :=
  ⟨(congrArg _ (same.keep (off := 136) (n := 4) (by decide))).trans head.version,
    (same.keep (off := 144) (by decide)).trans head.ins,
    (same.keep (off := 152) (by decide)).trans head.numIn,
    (same.keep (off := 160) (by decide)).trans head.capIn,
    (same.keep (off := 168) (by decide)).trans head.outs,
    (same.keep (off := 176) (by decide)).trans head.numOut,
    (same.keep (off := 184) (by decide)).trans head.capOut,
    (congrArg _ (same.keep (off := 192) (n := 4) (by decide))).trans head.lockTime⟩

/-- The local header survives a store outside it. -/
theorem Header.store (head : Header c a b m heap) {off n : Nat}
    (gap : off + n ≤ 136 ∨ 200 ≤ off) (fits : off + n ≤ 248) (v : Word) :
    Header c a b m (storeLE n heap (c.sp + BitVec.ofNat 64 off) v) := by
  have keep (k w : Nat) (low : 136 ≤ k) (high : k + w ≤ 200) :=
    slot_apart (c := c) (off := off) (n := n) (k := k) (w := w) (by omega) fits (by omega) heap v
  exact ⟨(congrArg _ (keep 136 4 (by decide) (by decide))).trans head.version,
    (keep 144 8 (by decide) (by decide)).trans head.ins,
    (keep 152 8 (by decide) (by decide)).trans head.numIn,
    (keep 160 8 (by decide) (by decide)).trans head.capIn,
    (keep 168 8 (by decide) (by decide)).trans head.outs,
    (keep 176 8 (by decide) (by decide)).trans head.numOut,
    (keep 184 8 (by decide) (by decide)).trans head.capOut,
    (congrArg _ (keep 192 4 (by decide) (by decide))).trans head.lockTime⟩

/-- An allocation of the copy. -/
theorem Entry.table (entry : Entry p H c s) (make : MakesTables p lib H)
    (still : Still H c spent s.mem t.mem) {e : Element} (known : e ∈ elements)
    (desc : (e.base, e.image) ∈ Clone.types) {link : Word}
    (pc : t.pc = btcdRV64MakeSliceTrampolineBase) (back : t.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : t.regs 2 = c.sp) (type : t.regs 10 = e.base)
    (size : t.regs 11 = word n ∧ t.regs 12 = word n) (small : n < 2 ^ 63)
    (room : spent + H.charge (e.width * n) ≤ H.room s.mem)
    {post : State → Prop}
    (next : ∀ u, u.pc = link → u.regs 2 = c.sp → u.regs 27 = t.regs 27 →
      SliceReply p H (e.width * n) t u → (u.regs 10).toNat % 8 = 0 →
      Still H c (spent + H.charge (e.width * n)) s.mem u.mem → c.Same t.mem u.mem →
      Served p lib post u) : Served p lib post t := by
  have site := entry.site still
  have jump : (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) ∈ texts :=
    .tail _ (.head _)
  have body : (btcdRV64MakeSliceBase, btcdRV64MakeSlice) ∈ texts := .tail _ (.tail _ (.head _))
  have used := still.grown.room
  exact make.enter (site.code _ jump) (entry.code _ jump).1 (site.code _ body) known
    (site.types _ desc) ((entry.types _ desc).1.mono fun _ h => h.read) pc back even type size
    small (by omega) fun u reply lined => next u (reply.pc.trans back) (reply.stack.trans stack)
      reply.thread reply lined (still.alloc stack reply) fun i hi =>
        reply.kept _ (by rw [stack]; exact entry.held hi still)

/-- The state after both tables are allocated and the header is written. -/
structure Tabled (p : Permissions) (H : GoHeap) (c : Call) (m : Memory) (a b : Word)
    (t : State) : Prop where
  /-- The next instruction loads the number of inputs again. -/
  pc : t.pc = btcdRV64ShallowCopyTxBase + 182
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The transaction. -/
  tx : t.regs 5 = c.tx
  /-- The saved words. -/
  saved : Saved c t.mem
  /-- The header. -/
  head : Header c a b m t.mem
  /-- Two blocks were taken from the heap. -/
  still : Still H c (H.charge (8 * count m (c.tx + 8)) + H.charge (8 * count m (c.tx + 32)))
    m t.mem
  /-- The input table. -/
  ins : Block p H m t.mem a (8 * count m (c.tx + 8))
  /-- The output table. -/
  outs : Block p H m t.mem b (8 * count m (c.tx + 32))
  /-- The tables do not overlap. -/
  apart : DisjointRead a (8 * count m (c.tx + 8)) b (8 * count m (c.tx + 32))

/-- The low four bytes of a word. -/
theorem low_four (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

private theorem started (entry : Entry p H c s) :
    CheckedArrives p s (fun t => t.pc = btcdRV64ShallowCopyTxBase + 72 ∧ t.regs 2 = c.sp ∧
      t.regs 27 = c.thread ∧ t.regs 10 = c.tx ∧ Saved c t.mem ∧ Still H c 0 s.mem t.mem) := by
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ texts := .head _
  obtain ⟨text, _, image⟩ := entry.code _ main
  have bound := entry.bound
  obtain ⟨t, path, pc, sp, g, x10, mem⟩ := cloneStart (r := s.regs) image text
    (Deletion.codeApart entry.write text.2) entry.write entry.aligned entry.stack
    (by
      rw [entry.stack, entry.thread, BitVec.add_assoc]
      exact bound)
    (by rw [entry.thread]; exact ⟨entry.guard.1, entry.guard.2.mono fun _ h => h.read⟩)
  rw [← entry.pc] at path
  have writes : Changes c.frame s.mem t.mem := by
    rw [mem]
    unfold cloneSaved
    exact ((frame_store (off := 0) (n := 8) (by decide) _ _).trans (slot_store _ _)).trans
      (frame_store (off := 72) (n := 64) (by decide) _ _)
  refine ⟨t, path, pc, sp, g.trans entry.thread, x10.trans entry.arg, ⟨?_, ?_⟩,
    .stack .start entry.records writes⟩
  · have first : readLE t.mem (c.sp + 0) 8 = c.back := by
      rw [mem]
      unfold cloneSaved
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact (Scan.read_eight _ _ _).trans entry.back
    rwa [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at first
  rw [mem]
  unfold cloneSaved
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact (Scan.read_eight _ _ _).trans entry.arg

/-- The numbers of inputs and outputs are small. -/
theorem Entry.counts (entry : Entry p H c s) :
    count s.mem (c.tx + 8) ≤ 2 ^ 61 ∧ count s.mem (c.tx + 32) ≤ 2 ^ 61 := by
  have ins := entry.tx.ins.1
  have outs := entry.tx.outs.1
  exact ⟨by omega, by omega⟩

/-- A field of the transaction header can be read. -/
theorem Entry.field (entry : Entry p H c s) {off n : Nat} (fits : off + n ≤ 64)
    (even : off % 8 = 0) (width : n = 8 ∨ n = 4) :
    DataAccess p.readable (c.tx + BitVec.ofNat 64 off) n := by
  refine ⟨?_, (entry.tx.header.field off n fits).mono fun _ h => h.read⟩
  have aligned := entry.lined.header
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases width with rfl | rfl <;> omega

/-- The reads of the header after its eight stores. -/
private theorem header_reads {sp tx : Word} {n k : Word} (tag : readLE m (sp + 64) 8 = n)
    (size : readLE m (sp + 56) 8 = k) (table : readLE m (sp + 224) 8 = a) :
    let heap := cloneHeader m sp tx b
    (readLE heap (sp + 136) 4).truncate 32 = (readLE m tx 4).truncate 32 ∧
    readLE heap (sp + 144) 8 = a ∧ readLE heap (sp + 152) 8 = n ∧
    readLE heap (sp + 160) 8 = n ∧ readLE heap (sp + 168) 8 = b ∧
    readLE heap (sp + 176) 8 = k ∧ readLE heap (sp + 184) 8 = k ∧
    (readLE heap (sp + 192) 4).truncate 32 = (readLE m (tx + 56) 4).truncate 32 := by
  intro heap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold heap cloneHeader <;> dsimp only
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [readLE_store32]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
      decide_true, Bool.true_and, ↓reduceIte, Bool.and_eq_right_iff_imp, decide_eq_true_eq]
    omega
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans table
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans tag
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans tag
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans size
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans size
  exact readLE_store32 _ _ _

private theorem header_writes {sp tx : Word} (at_ : c.sp = sp) :
    Changes c.frame m (cloneHeader m sp tx b) := by
  subst at_
  refine Changes.framed (base := c.sp) (size := 232) (fun a n gap => ?_) List.mem_cons_self
  refine cloneHeader_frame a n fun i hi => ?_
  have := gap i hi
  omega

/-- The two allocations and the header. -/
theorem Entry.tabled (entry : Entry p H c s) (make : MakesTables p lib H) :
    Served p lib (fun t => ∃ a b, Tabled p H c s.mem a b t) s := by
  have main : (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx) ∈ Clone.texts := .head _
  have text := (entry.code _ main).1
  have safe := Deletion.codeApart entry.write text.2
  have write := entry.write
  have read := entry.read
  have even := entry.aligned
  have few := entry.counts
  have room := entry.room
  unfold cost at room
  have numIn {spent : Nat} {heap : Memory} (still : Still H c spent s.mem heap) :
      readLE heap (c.tx + 16) 8 = word (count s.mem (c.tx + 8)) := by
    rw [count_word, BitVec.add_assoc]
    exact still.read (entry.tx.header.field 16 8 (by decide))
  have numOut {spent : Nat} {heap : Memory} (still : Still H c spent s.mem heap) :
      readLE heap (c.tx + 40) 8 = word (count s.mem (c.tx + 32)) := by
    rw [count_word, BitVec.add_assoc]
    exact still.read (entry.tx.header.field 40 8 (by decide))
  refine Served.block (started entry) fun t ⟨tpc, tsp, tg, t10, saved, still⟩ => ?_
  have site := entry.site still
  have request := cloneReserve (r := t.regs) (site.code _ main) text safe write even tsp
    (by rw [t10]; exact entry.field (off := 16) (by decide) (by decide) (.inl rfl))
  rw [← tpc, t10, numIn still] at request
  refine Served.block request fun u ⟨upc, link, usp, ug, kind, len, cap, umem⟩ => ?_
  have writes : Changes c.frame t.mem u.mem := by
    rw [umem]
    exact frame_store (off := 64) (n := 8) (by decide) _ _
  have still := still.stack entry.records writes
  have saved : Saved c u.mem := by
    rw [umem]
    exact saved.store (off := 64) (by decide) (by decide) _
  have tag : readLE u.mem (c.sp + 64) 8 = word (count s.mem (c.tx + 8)) := by
    rw [umem]
    exact Scan.read_eight _ _ _
  refine entry.table make still (e := ⟨btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType, 8⟩)
    (n := count s.mem (c.tx + 8)) (.head _) (.head _) upc link (by decide) usp kind ⟨len, cap⟩
    (by omega) (by simp only; omega) fun v vpc vsp vg reply lined next same => ?_
  simp only at reply next
  have ins := Block.new still reply lined
  have tag := (same.keep (off := 64) (by decide)).trans tag
  have saved := saved.after same
  have still := next
  clear next same writes umem
  have site := entry.site still
  have request := cloneOutput (r := v.regs) (site.code _ main) text safe write read even vsp
    saved.tx (entry.field (off := 40) (by decide) (by decide) (.inl rfl)) (by
      have away := (entry.tx.header.field 40 8 (by decide)).2
      intro i hi
      have := (away i hi).off.1
      have bound := c.sp.isLt
      have place := (c.tx + 40 + BitVec.ofNat 64 i).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at this ⊢
      omega)
  rw [← vpc, numOut still] at request
  refine Served.block request fun w ⟨wpc, link, wsp, wg, kind, len, cap, wmem⟩ => ?_
  have writes : Changes c.frame v.mem w.mem := by
    rw [wmem]
    exact (frame_store (off := 224) (n := 8) (by decide) _ _).trans
      (frame_store (off := 56) (n := 8) (by decide) _ _)
  have ins := ins.after (Still.stack .start entry.records writes).grown.live
  have still := still.stack entry.records writes
  have saved : Saved c w.mem := by
    rw [wmem]
    exact (saved.store (off := 224) (by decide) (by decide) _).store (off := 56) (by decide)
      (by decide) _
  have tag : readLE w.mem (c.sp + 64) 8 = word (count s.mem (c.tx + 8)) := by
    rw [wmem]
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact tag
  have size : readLE w.mem (c.sp + 56) 8 = word (count s.mem (c.tx + 32)) := by
    rw [wmem]
    exact Scan.read_eight _ _ _
  have table : readLE w.mem (c.sp + 224) 8 = v.regs 10 := by
    rw [wmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  clear writes wmem
  refine entry.table make still (e := ⟨btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType, 8⟩)
    (n := count s.mem (c.tx + 32)) (.tail _ (.head _)) (.tail _ (.head _)) wpc link (by decide) wsp
    kind ⟨len, cap⟩ (by omega) (by simp only; omega) fun y ypc ysp yg reply lined next same => ?_
  simp only at reply next
  have outs := Block.new still reply lined
  have apart := ins.apart reply
  have ins := ins.after reply.grown.live
  have tag := (same.keep (off := 64) (by decide)).trans tag
  have size := (same.keep (off := 56) (by decide)).trans size
  have table := (same.keep (off := 224) (by decide)).trans table
  have saved := saved.after same
  have still := next
  clear next same
  have site := entry.site still
  obtain ⟨z, wipe, zpc, zsp, zg, z10, zmem⟩ := cloneClear (r := y.regs) (site.code _ main) text safe
    write even ysp
  rw [← ypc] at wipe
  have writes : Changes c.frame y.mem z.mem := by
    rw [zmem]
    exact frame_store (off := 136) (n := 64) (by decide) _ _
  have ins := ins.after (Still.stack .start entry.records writes).grown.live
  have outs := outs.after (Still.stack .start entry.records writes).grown.live
  have still := still.stack entry.records writes
  have saved : Saved c z.mem := by
    rw [zmem]
    exact saved.store (off := 136) (by decide) (by decide) _
  have tag : readLE z.mem (c.sp + 64) 8 = word (count s.mem (c.tx + 8)) := by
    rw [zmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact tag
  have size : readLE z.mem (c.sp + 56) 8 = word (count s.mem (c.tx + 32)) := by
    rw [zmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact size
  have table : readLE z.mem (c.sp + 224) 8 = v.regs 10 := by
    rw [zmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact table
  clear writes zmem
  have site := entry.site still
  have fields := header_reads (b := z.regs 10) (tx := c.tx) tag size table
  dsimp only at fields
  have lock := entry.field (off := 56) (n := 4) (by decide) (by decide) (.inr rfl)
  obtain ⟨o, fill, opc, osp, og, o5, o10, omem⟩ := cloneInputs (r := z.regs) (site.code _ main) text
    safe write read even zsp saved.tx
    (by simpa using entry.field (off := 0) (n := 4) (by decide) (by decide) (.inr rfl)) lock (by
      have away := (entry.tx.header.field 56 4 (by decide)).2
      exact fun i hi => (away i hi).away)
  rw [← zpc] at fill
  rw [← omem] at fields
  have writes : Changes c.frame z.mem o.mem := by
    rw [omem]
    exact header_writes rfl
  have ins := ins.after (Still.stack .start entry.records writes).grown.live
  have outs := outs.after (Still.stack .start entry.records writes).grown.live
  have version : (readLE z.mem c.tx 4).truncate 32 = (readLE s.mem c.tx 8).truncate 32 := by
    rw [low_four, still.read (by simpa using entry.tx.header.field 0 8 (by decide))]
  have lockTime : (readLE z.mem (c.tx + 56) 4).truncate 32 =
      (readLE s.mem (c.tx + 56) 8).truncate 32 := by
    rw [low_four]
    exact congrArg _ (still.read (entry.tx.header.field 56 8 (by decide)))
  have still := still.stack entry.records writes
  refine .code (wipe.trans fill) (.done ⟨v.regs 10, y.regs 10, {
    pc := opc
    stack := osp
    thread := og.trans (zg.trans (yg.trans (wg.trans (vg.trans (ug.trans tg)))))
    tx := o5
    saved := by
      rw [omem]
      unfold cloneHeader
      refine Saved.store (off := 192) (n := 4) ?_ (by decide) (by decide) _
      refine Saved.store (off := 184) (n := 8) ?_ (by decide) (by decide) _
      refine Saved.store (off := 176) (n := 8) ?_ (by decide) (by decide) _
      refine Saved.store (off := 168) (n := 8) ?_ (by decide) (by decide) _
      refine Saved.store (off := 160) (n := 8) ?_ (by decide) (by decide) _
      refine Saved.store (off := 152) (n := 8) ?_ (by decide) (by decide) _
      refine Saved.store (off := 144) (n := 8) ?_ (by decide) (by decide) _
      exact saved.store (off := 136) (n := 4) (by decide) (by decide) _
    head := by
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fields
      exact ⟨f1.trans version, f2, f3, f4, f5.trans z10, f6, f7, f8.trans lockTime⟩
    still := by simpa using still
    ins := ins
    outs := outs
    apart := apart }⟩)

end BtcLean.Impl.ISA.RV64.Clone
