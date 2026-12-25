import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.RV64.SavedStackGet
import BtcLean.Impl.ISA.RV64.ScriptHashSave
import BtcLean.Impl.ISA.RV64.ScriptHashSelect

/-!
  # Step saves the stack and turns to the locking script on RV64

  For a marked P2SH spend, the end of the unlocking script saves the stack.
  Step then loads the locking script. This joins the two blocks of Step with
  the call to getStack between them.

  Checked claims:
  * Every run reaches the tokenizer setup with the locking script's header.
  * The engine then holds a new array with the headers of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (resetCounters)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m heap : Memory} {r : Nat → Word} {vm pair items data len cap g : Word}
  {n : Nat}

/-- Writes to an object of the routine keep its frame. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.wrote {o : Word} {k : Nat} {start : Memory}
    (f : GoFrame p H a g I start m) (own : GoOwned p H a I o k m)
    (writes : Framed m heap o k) :
    GoFrame p H a g I start heap ∧ GoOwned p H a I o k heap := by
  have e : GoEffect p writerAssert H a.sp [(o, k)] 0 m heap :=
    own.own (List.mem_singleton_self _) (Changes.framed writes (List.mem_singleton_self _))
  refine ⟨f.after e fun x mem r one => ?_, own.after e.grown⟩
  obtain rfl := List.mem_singleton.mp one
  exact own.apart x mem

/-- The bytes of an object. -/
def Inner (o : Word) (k : Nat) (x : Word) : Prop := (x - o).toNat < k

/-- The object itself becomes an input. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.fix {o : Word} {k : Nat} (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I o k m) : GoFrame p H a g (fun x => I x ∨ Inner o k x) m m := by
  have back (x : Word) : o + word (x - o).toNat = x := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact f.protect (fun x mem => back x ▸ own.off.2 _ mem) fun x mem => back x ▸ own.safe.2 _ mem

/-- A field of the object lies in it. -/
theorem inner {o : Word} {k off size : Nat} (span : o.toNat + k ≤ 2 ^ 64) (fits : off + size ≤ k) :
    Span (fun x => I x ∨ Inner o k x) (o + word off) size := by
  refine Span.field (n := k) ⟨span, fun i hi => .inr ?_⟩ off size fits
  change (o + word i - o).toNat < k
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  omega

/-- The callee may use the area below the frame and its lowest `low` bytes. The
words of the frame above them keep their values. -/
theorem frameKept {low off cost : Nat} (f : GoFrame p H a g I m m)
    (h : StackArea.Step H ⟨a.sp, a.depth, low⟩ cost m heap) (above : low ≤ off)
    (fits : off + 8 ≤ a.top) : readLE heap (a.sp + word off) 8 = readLE m (a.sp + word off) 8 := by
  have same : a.callee 0 a.depth low = ⟨a.sp, a.depth, low⟩ :=
    congrArg (fun b => (⟨b, a.depth, low⟩ : StackArea)) (BitVec.sub_zero _)
  rw [← same] at h
  have span := (f.held.base f.held.read).field off 8 fits
  refine Taproot.read_kept (P := fun x => ∃ i, i < 8 ∧ x = a.sp + word (off + i)) ?_
    ⟨span.1, fun i hi => ⟨i, hi, by
      rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]⟩⟩
  rintro x ⟨i, hi, rfl⟩
  exact h.above f.held f.used (by omega) (by omega) (by omega)

/-- What Step holds when it has loaded a script header. -/
structure Loading (a : StackArea) (g data len cap : Word) (t : State) : Prop where
  /-- The tokenizer setup follows. -/
  pc : t.pc = btcdRV64EngineStepBase + 982
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The script version is zero. -/
  zero : t.regs 5 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = 0
  /-- The header of the script. -/
  header : t.regs 7 = data ∧ t.regs 8 = len ∧ t.regs 6 = cap

/-- Every run saves the stack and loads the locking script. -/
theorem saveRun (alloc : MakesTables p lib H) (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (deep : 40 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (code : Linked p I m (btcdRV64GetStackBase, btcdRV64GetStack))
    (jump : Linked p I m (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (body : Linked p I m (btcdRV64MakeSliceBase, btcdRV64MakeSlice))
    (desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      BtcLean.Impl.Btcd.RiscV.Text.Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + 264) 8 = vm)
    (first : readLE m (vm + 152) 8 = 0) (marked : readLE m (vm + 82) 1 = 1)
    (version : readLE m (vm + 80) 2 = 0)
    (stack : readLE m (vm + 288) 8 = items ∧ readLE m (vm + 296) 8 = word n) (few : n < 2 ^ 31)
    (source : Span I items (24 * n) ∧ Span p.readable items (24 * n) ∧ items.toNat % 8 = 0)
    (list : readLE m (vm + 128) 8 = pair ∧ readLE m (vm + 136) 8 = 2)
    (array : Span I pair 48 ∧ Span p.readable pair 48 ∧ pair.toNat % 8 = 0)
    (header : SliceAt m (pair + 24) data len cap) (notEmpty : len ≠ 0)
    (room : H.charge (24 * n) ≤ H.room m)
    (next : ∀ t u q, Loading a g data len cap t →
      New p H ⟨a.sp, a.depth, 16⟩ items n (saving m vm) u q →
      t.mem = storeLE 8 (saveSlice u vm q (word n) (word n)) (vm + 168) 0 →
      Served p lib post t) :
    Served p lib post ⟨btcdRV64EngineStepBase + 292, r, m⟩ := by
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have code' {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  have slot (off : Nat) (fits : off + 8 ≤ 296) : DisjointRead vm 440 (a.sp + word off) 8 :=
    (own.frame f (off := off) (l := 8) (by omega)).flip
  refine Served.block (saveCall step.2.2 step.1 (code' step.2.1) read f.aligned own.read own.write
    align top saved first marked) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link, sp1, g1, arg, mem⟩
  dsimp only at at1 link sp1 g1 arg mem
  subst pc m1
  have writes : Framed m (saving m vm) vm 440 := Framed.write (by decide)
    (Framed.write (by decide) (Framed.write (by decide) fun _ _ _ => rfl))
  obtain ⟨f1, own1⟩ := f.wrote own writes
  have both := f1.rebase.fix own1
  have view := both.enter (d := a.depth) (top := 16) le_rfl (by omega)
  have more {b : Word} {k : Nat} (span : Span I b k) :
      Span (fun x => I x ∨ Inner vm 440 x) b k := span.mono fun _ => .inl
  have lift {t : Word × Array (BitVec 8)} (l : Linked p I m t) :
      Linked p (fun x => I x ∨ Inner vm 440 x) (saving m vm) t :=
    ⟨l.1, more l.2.1, f1.mapped l.2.1 l.2.2⟩
  have items1 : readLE (saving m vm) (vm + 288) 8 = items ∧
      readLE (saving m vm) (vm + 288 + 8) 8 = word n := by
    rw [BitVec.add_assoc]
    simp (disch := decide) only [saving, resetCounters, DisjointRead.read_field]
    exact stack
  have room1 : H.charge (24 * n) ≤ H.room (saving m vm) := by
    have e : GoEffect p writerAssert H a.sp [(vm, 440)] 0 m (saving m vm) :=
      own.own (List.mem_singleton_self _) (Changes.framed writes (List.mem_singleton_self _))
    simpa using room.trans e.grown.room
  refine getStack_run alloc view deep le_rfl (lift code) (lift jump) (lift body)
    ⟨desc.1, more desc.2.1, f1.mapped desc.2.1 desc.2.2⟩
    ⟨more barrier.1, barrier.2.1, (f1.read barrier.1).trans barrier.2.2⟩
    ⟨inner own.read.1 (by decide), own.read.field 288 24 (by decide), ?_⟩ items1 few
    ⟨more source.1, source.2⟩ sp1 (g1.trans thread) arg (by rw [link]; decide) room1 ?_
  · have := own.read.1
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rintro ⟨pc, r2, u⟩ got
  have at2 := got.pc.trans link
  have copy := got.copy
  have size := got.size
  have sp2 := got.stack
  have g2 := got.thread
  dsimp only at at2 copy size sp2 g2
  subst pc
  have view3 := GoFrame.stepped view copy.step
  have same {b : Word} {k : Nat} (span : Span (fun x => I x ∨ Inner vm 440 x) b k) :
      readLE u b k = readLE (saving m vm) b k := view3.read span
  have code3 {t : Word × Array (BitVec 8)} (l : Linked p I m t) :
      BtcLean.Impl.Btcd.RiscV.Text.Mapped t.1 t.2 u := view3.mapped (lift l).2.1 (lift l).2.2
  have saved3 : readLE u (a.sp + 264) 8 = vm :=
    (frameKept f1.rebase copy.step (off := 264) (by decide) (by omega)).trans
      ((writes _ _ (slot 264 (by decide))).trans saved)
  refine Served.block (saveReturn (code3 step) step.1 (code' step.2.1) read f.aligned own.write
    align barrier.2.1 ((same (more barrier.1)).trans ((f1.read barrier.1).trans barrier.2.2))
    ((code' barrier.1).storeField 264 24 (by decide)) sp2 saved3 ⟨rfl, size⟩) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, sp3, g3, engine, mem⟩
  dsimp only at at3 sp3 g3 engine mem
  subst pc m3
  have writes3 : Framed u (saveSlice u vm (r2 10) (word n) (word n))
      vm 440 := Framed.write (by decide)
    (Framed.write (by decide) (Framed.write (by decide) fun _ _ _ => rfl))
  have bound := own.read.1
  have field (off k : Nat) (fits : off + k ≤ 440) :
      readLE u (vm + word off) k = readLE (saving m vm) (vm + word off) k :=
    same (inner bound fits)
  have input {b : Word} {k : Nat} (span : Span I b k) :
      readLE (saveSlice u vm (r2 10) (word n) (word n)) b k = readLE m b k :=
    (writes3 _ _ (code' span)).trans ((same (more span)).trans (f1.read span))
  have row (off : Nat) (fits : off + 8 ≤ 48) := input (array.1.field off 8 fits)
  have h0 := field 152 8 (by decide)
  have h1 := field 136 8 (by decide)
  have h2 := field 128 8 (by decide)
  have h3 := field 80 2 (by decide)
  simp (disch := decide) only [saving, resetCounters, DisjointRead.read_field, word,
    Scan.read_eight, BitVec.ofNat_eq_ofNat] at h0 h1 h2 h3
  simp only [BitVec.ofNat_eq_ofNat] at list version
  refine Served.block (selectScript (k := 1) (c := 2) (arr := pair) (data := data) (len := len)
    (cap := cap) (writes3.mapped (code' step.2.1) (code3 step)) step.1 (code' step.2.1) own.read
    own.write align engine ?_ ?_ (by decide) (by decide) ?_ ?_ ?_ notEmpty (code' array.1)
    array.2.1 array.2.2) ?_
  · simp (disch := decide) only [saveSlice, DisjointRead.read_field]
    exact h0
  · simp (disch := decide) only [saveSlice, DisjointRead.read_field]
    exact h1.trans list.2
  · simp (disch := decide) only [saveSlice, DisjointRead.read_field]
    exact h2.trans list.1
  · simp (disch := decide) only [saveSlice, DisjointRead.read_field]
    exact h3.trans version
  · have b0 := row 24 (by decide)
    have b1 := row 32 (by decide)
    have b2 := row 40 (by decide)
    simp only [SliceAt, BitVec.add_assoc] at header ⊢
    exact ⟨b0.trans header.1, b1.trans header.2.1, b2.trans header.2.2⟩
  rintro t ⟨at4, sp4, g4, z1, z2, z3, d, l, c, mem⟩
  exact next t u (r2 10) ⟨at4, sp4.trans sp3, g4.trans (g3.trans g2), ⟨z1, z2, z3⟩, ⟨d, l, c⟩⟩
    copy mem

end BtcLean.Impl.ISA.RV64.ScriptHash
