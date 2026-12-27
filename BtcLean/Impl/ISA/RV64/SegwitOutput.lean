import BtcLean.Impl.ISA.RV64.HashDriverRun
import BtcLean.Impl.ISA.RV64.WireRuns
import BtcLean.Impl.ISA.SegwitImages

/-!
  # The closure that hashes one output on RV64

  For the hash type SINGLE the BIP143 serializer passes a second closure to
  DoubleHashRaw. The closure captures the transaction and the index, and it
  writes the output at the index with wire.WriteTxOut.

  Checked claims:
  * For every index of an output the closure serializes this output.
-/

namespace BtcLean.Impl.ISA.RV64.SegwitOutput

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The entry of the closure. -/
local notation "fn" => btcdRV64WitnessSingleOutputFuncBase

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g c tx x row : Word}
  {depth e fee i : Nat}
  {I : Word → Prop} {start m : Memory} {r : Nat → Word}

/-- The frame after the prologue. The arguments go to the slots of the
caller. -/
private def spilled (m : Memory) (sp link tab d : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0#64) link) (sp + 0#64) link)
    (sp + 48#64) tab) (sp + 56#64) d

/-- The prologue saves the link and the arguments. -/
private theorem prologue (code : Mapped fn btcdRV64WitnessSingleOutputFunc m)
    (ex : TextAccess p fn btcdRV64WitnessSingleOutputFunc.size)
    (f : GoFrame p H ⟨sp, depth, 64⟩ g I start m) (stack : r 2 = sp + 40) (thread : r 27 = g)
    (guard : (readLE m (g + 16) 8).toNat < (sp + 40).toNat) :
    CheckedArrives p ⟨fn, r, m⟩ (fun t => t.pc = fn + 38 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧
      t.regs 26 = r 26 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.mem = spilled m sp (r 1) (r 10) (r 11)) := by
  have slot (o : Word) (k : Nat) (ok : Slot 64 o k) : DataAccess p.writable (sp + o) k := f.grant ok
  rw [show fn = fn + 0#64 from (BitVec.add_zero _).symm]
  rv_window code ex
  rw [stack, thread]
  refine ⟨⟨f.guard.1, f.guard.2.1⟩, ?_⟩
  have taken : (if decide ((readLE m (g + 16) 8).toNat < (sp + 40).toNat) = true then
      fn + 24#64 else fn + 8#64) = fn + 24#64 := ite_eq_left (decide_eq_true guard)
  rw [taken]
  rv_window code ex
  rw [stack]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg]
  refine putCode code ex (slot _ _ (by decide)) fun code => ?_
  rv_window code ex
  rw [stack]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg]
  refine putCode code ex (slot _ _ (by decide)) fun code => ?_
  rv_window code ex
  refine putCode code ex (slot _ _ (by decide)) fun code => ?_
  rv_window code ex
  refine putCode code ex (slot _ _ (by decide)) fun code => ?_
  exact ⟨_, .refl, rfl, BitVec.add_zero _, thread, rfl, rfl, rfl, rfl⟩

/-- The closure loads the output and enters WriteTxOut. -/
private theorem enter (code : Mapped fn btcdRV64WitnessSingleOutputFunc m)
    (ex : TextAccess p fn btcdRV64WitnessSingleOutputFunc.size)
    (stack : r 2 = sp) (thread : r 27 = g) (closure : r 26 = c)
    (txRead : DataAccess p.readable (c + 8) 8) (indexRead : DataAccess p.readable (c + 16) 8)
    (txAt : readLE m (c + 8) 8 = tx) (indexAt : readLE m (c + 16) 8 = x)
    (count : DataAccess p.readable (tx + 40) 8) (table : DataAccess p.readable (tx + 32) 8)
    (entry : DataAccess p.readable (readLE m (tx + 32) 8 + x <<< 3) 8)
    (inside : x.toNat < (readLE m (tx + 40) 8).toNat)
    (rowAt : readLE m (readLE m (tx + 32) 8 + x <<< 3) 8 = row) :
    CheckedArrives p ⟨fn + 38, r, m⟩ (fun t => t.pc = btcdRV64WriteTxOutBase ∧
      t.regs 1 = fn + 74 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = 0 ∧ t.regs 13 = 0 ∧ t.regs 14 = row ∧ t.mem = m) := by
  rv_window code ex
  simp only [closure, txAt, indexAt]
  refine ⟨txRead, indexRead, count, ?_⟩
  have next : (if decide ((readLE m (tx + 40) 8).toNat ≤ x.toNat) = true then fn + 88#64
      else fn + 54#64) = fn + 54#64 := ite_eq_right (by simpa using inside)
  rw [next]
  rv_window code ex
  simp only [rowAt]
  exact ⟨table, entry, _, .refl, by dsimp only; decide, rfl, stack, thread, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- The closure returns without an error. -/
private theorem leave (code : Mapped fn btcdRV64WitnessSingleOutputFunc m)
    (ex : TextAccess p fn btcdRV64WitnessSingleOutputFunc.size) (stack : r 2 = sp)
    (read : DataAccess p.readable sp 8) (saved : readLE m sp 8 = x) (even : x &&& ~~~1 = x) :
    CheckedArrives p ⟨fn + 74, r, m⟩ (fun t => t.pc = x ∧ t.regs 2 = sp + 40 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_window code ex
  rw [stack]
  exact ⟨read, by rw [saved]; exact even, rfl, trivial⟩

/-- The code that the closure runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(fn, btcdRV64WitnessSingleOutputFunc), (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut)]

/-- The closure serializes the output at its index. -/
theorem serializes (code : ∀ t ∈ texts, Linked p I start t) (wire : WireRuns p lib H e fee I start)
    (deep : e + 40 ≤ depth) (captured : c.toNat % 8 = 0 ∧ Span p.readable c 24 ∧ Span I c 24)
    (txAt : readLE start (c + 8) 8 = tx) (indexAt : readLE start (c + 16) 8 = word i)
    (spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx) (lined : TxRead.Aligned start tx)
    (inside : i < TxRead.count start (tx + 32))
    (short : TxRead.count start (TxRead.entry start (tx + 32) i + 8) < 2 ^ 60)
    (full : TxRead.count start (TxRead.entry start (tx + 32) i + 8) ≤
        (readLE start (TxRead.entry start (tx + 32) i + 24) 8).toNat ∧
      (readLE start (TxRead.entry start (tx + 32) i + 24) 8).toNat < 2 ^ 63) :
    HashDriver.Serializes p lib H depth fee I start fn c
      (Codec.encode (TxRead.output start (TxRead.entry start (tx + 32) i))) := by
  intro s pc closure even f table cached sink room
  have low := f.held.deep
  have bound := f.bound
  dsimp only at low bound
  obtain ⟨sp, base⟩ : ∃ sp, sp = s.regs 2 - word 40 := ⟨_, rfl⟩
  have num : sp.toNat = (s.regs 2).toNat - 40 := by rw [base]; exact StackArea.below_nat (by omega)
  have stack : s.regs 2 = sp + 40 := by rw [base]; exact (BitVec.sub_add_cancel _ _).symm
  have frame : GoFrame p H ⟨sp, depth - 40, 64⟩ (s.regs 27) I start s.mem := by
    rw [base]
    exact f.callee (k := 40) (d := depth - 40) (top := 64) (by dsimp only; omega)
      (by decide : 64 ≤ 40 + 24) rfl
  have owned : GoSink p H ⟨sp, depth - 40, 64⟩ I (s.regs 11) [] s.mem := by
    refine ⟨?_, sink.aligned, sink.stream⟩
    rw [base]
    exact sink.toGoOwned.callee f (k := 40) (d := depth - 40) (top := 64) (by dsimp only; omega)
      (by decide : 64 ≤ 40 + 24)
  have first := code _ (.head _)
  refine .block (prologue (r := s.regs) (first.now frame) first.1 frame stack rfl (by
    rw [frame.read frame.guard.2.2, ← stack]
    omega) |> from_pc pc) fun t ⟨tpc, t2, t27, t26, t10, t11, tm⟩ => ?_
  have writes : Changes [(sp, 8), (sp + 48, 16)] s.mem t.mem := by
    rw [tm]
    exact ((Changes.store (off := 0) (.head _) (by decide) rfl _ _).trans
      (.store (off := 0) (.head _) (by decide) rfl _ _)).trans
      ((Changes.store (off := 0) (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm _ _).trans
        (.store (off := 8) (.tail _ (.head _)) (by decide) (by rw [BitVec.add_assoc]; rfl) _ _))
  have outside {x : Word} (off : (StackArea.mk sp (depth - 40) 64).Off x) :
      Outside [(sp, 8), (sp + 48, 16)] x := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.held.off_base off (by decide : 8 ≤ 64)
    exact frame.held.off_high off (off := 48) (by decide : 48 + 16 ≤ 64)
  have e1 : GoEffect p writerAssert H sp [(sp, 8), (sp + 48, 16)] 0 s.mem t.mem :=
    .changes writes fun x mine => outside (frame.held.records x mine)
  have f1 := frame.after e1 fun x mem => outside (frame.off x mem)
  have o1 := owned.after e1 fun r mem i hi =>
    outside (owned.off.2 i hi) r mem
  have word8 (off : Nat) (fits : off + 8 ≤ 24) (at_ : off % 8 = 0) :
      DataAccess p.readable (c + word off) 8 := by
    refine ⟨?_, captured.2.1.field off 8 fits⟩
    have := captured.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have header (off : Nat) (fits : off + 8 ≤ 64) (at_ : off % 8 = 0) :
      DataAccess p.readable (tx + word off) 8 ∧ Span I (tx + word off) 8 := by
    have span := spans.header.field off 8 fits
    refine ⟨⟨?_, span.mono fun _ h => h.1⟩, span.mono fun _ h => h.2⟩
    have := lined.header
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have small : i < 2 ^ 61 := by have := spans.outs.1; omega
  have shift : (word i) <<< 3 = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have slot := spans.outs.field (8 * i) 8 (by omega)
  have tableAt := f1.read (header 32 (by decide) rfl).2
  have countAt := f1.read (header 40 (by decide) rfl).2
  refine .block (enter (r := t.regs) (c := c) (tx := tx) (x := word i)
    (row := TxRead.entry start (tx + 32) i) (first.now f1) first.1 t2 t27 (t26.trans closure)
    (word8 8 (by decide) rfl) (word8 16 (by decide) rfl)
    ((f1.read (captured.2.2.field 8 8 (by decide))).trans txAt)
    ((f1.read (captured.2.2.field 16 8 (by decide))).trans indexAt)
    (header 40 (by decide) rfl).1 (header 32 (by decide) rfl).1 ?_ ?_ ?_ |> from_pc tpc)
    fun u ⟨upc, u1, u2, u27, u10, u11, u12, u13, u14, um⟩ => ?_
  · rw [shift, show readLE t.mem (tx + 32) 8 = _ from tableAt]
    refine ⟨?_, slot.mono fun _ h => h.1⟩
    have align := lined.outs
    change (readLE start (tx + 32) 8 + word (8 * i)).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · rw [show readLE t.mem (tx + 40) 8 = _ from countAt, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rwa [TxRead.count, BitVec.add_assoc] at inside
  · rw [shift, show readLE t.mem (tx + 32) 8 = _ from tableAt]
    exact f1.read (slot.mono fun _ h => h.2)
  rw [t10] at u10
  rw [t11] at u11
  obtain ⟨row, rowIs⟩ : ∃ row, row = TxRead.entry start (tx + 32) i := ⟨_, rfl⟩
  rw [← rowIs] at u14 short full ⊢
  have record : Span (fun x => p.readable x ∧ I x) row 32 := by
    rw [rowIs]
    exact spans.output i inside
  have lock : Span (fun x => p.readable x ∧ I x) (readLE start (row + 8) 8)
      (TxRead.count start (row + 8)) := by
    rw [rowIs]
    exact spans.lock i inside
  have fine : row.toNat % 8 = 0 := by
    rw [rowIs]
    exact lined.output i inside
  have ptrAt : readLE t.mem (row + 8) 8 = readLE start (row + 8) 8 :=
    f1.read ((record.field 8 8 (by decide)).mono fun _ h => h.2)
  have capAt : readLE t.mem (row + 24) 8 = readLE start (row + 24) 8 :=
    f1.read ((record.field 24 8 (by decide)).mono fun _ h => h.2)
  have lenAt : TxRead.count t.mem (row + 8) = TxRead.count start (row + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (f1.read ((record.field 16 8 (by decide)).mono fun _ h => h.2))
  have same : TxRead.output t.mem row = TxRead.output start row :=
    TxRead.output_kept (fun x h => f1.same x h.2) record lock
  have source {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Source p H ⟨sp, depth - 40, 64⟩ t.mem b n :=
    .input f1 (span.mono fun _ h => h.1) (span.mono fun _ h => h.2)
  have apart {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Clear [(s.regs 11, 120)] b n := .single fun j hj => sink.apart _ (span.2 j hj).2
  have target := code (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut) (.tail _ (.head _))
  have deep' : e ≤ depth - 40 := by omega
  refine (wire.output I start [] u (fun _ => id) (fun _ _ => rfl)
    ⟨upc, by rw [um]; exact target.now f1, by rw [u1]; decide,
      by rw [u2, u27, um]; exact f1.enter deep' (by decide : 40 ≤ 64)⟩
    (by rw [um, u10]; exact e1.tables _ table)
    (by rw [u2, u11, um]; exact o1.enter f1 deep' (by decide : 40 ≤ 64))
    (by
      rw [um, u14]
      change 0 + (List.ofFn _).length < _
      rw [List.length_ofFn]
      change 0 + TxRead.count t.mem (row + 8) < _
      omega) u12 u13 (by rw [u14]; exact fine)
    (by rw [u2, u14, um]; exact (source record).enter f1 deep' (by decide : 40 ≤ 64))
    (by rw [u11, u14]; exact apart record)
    (by rw [u2, u14, um, ptrAt, lenAt]; exact (source lock).enter f1 deep' (by decide : 40 ≤ 64))
    (by rw [u11, u14, um, ptrAt, lenAt]; exact apart lock)
    (by rw [u14, um, capAt, lenAt]; exact full)
    (by have := e1.grown.room; rw [um]; omega)).bind
    fun w ⟨⟨wpc, w2, w27⟩, _, stream, e2⟩ => ?_
  rw [u1] at wpc
  rw [u2] at w2
  rw [u27] at w27
  rw [u2, u11, um] at e2
  rw [u11, u14, um, same] at stream
  have spare2 : ∀ x, I x → Outside [(s.regs 11, 120), (sp + 8, 32)] x := fun x mem r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact sink.apart x mem
    exact f1.spare (l := 8) (n := 32) (by decide : 8 + 32 ≤ 64) x mem
  have f2 := f1.after e2 spare2
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have keep : readLE w.mem sp 8 = readLE t.mem sp 8 := by
    have safe := f1.slot (off := 0) (k := 8) (by decide : 0 + 8 ≤ 64)
    have gap := f1.clear (l := 8) (n := 32) (off := 0) (k := 8) (by decide) (by decide : 0 + 8 ≤ 64)
      (by decide : 8 + 32 ≤ 64)
    have miss := o1.toGoOwned.frame f1 (off := 0) (l := 8) (by decide : 0 + 8 ≤ 64)
    dsimp only at safe gap miss
    rw [zero] at safe gap miss
    refine e2.read safe fun r one => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact miss.flip
    exact gap
  have link : readLE t.mem sp 8 = s.regs 1 := by
    have a := frame.clear (l := 48) (n := 8) (off := 0) (k := 8) (by decide)
      (by decide : 0 + 8 ≤ 64) (by decide : 48 + 8 ≤ 64)
    have b := frame.clear (l := 56) (n := 8) (off := 0) (k := 8) (by decide)
      (by decide : 0 + 8 ≤ 64) (by decide : 56 + 8 ≤ 64)
    dsimp only at a b
    rw [zero] at a b
    rw [tm, spilled, show sp + 0#64 = sp from zero]
    exact (b.read_store _ _).trans ((a.read_store _ _).trans (Scan.read_eight _ _ _))
  have read : DataAccess p.readable sp 8 := by
    have a := f2.load (off := 0) (by decide : 0 + 8 ≤ 64) (by decide)
    dsimp only at a
    rwa [zero] at a
  refine Served.block (leave (r := w.regs) (first.now f2) first.1 w2 read (keep.trans link) even
    |> from_pc wpc) fun y ⟨ypc, y2, y27, ym⟩ => .done ⟨⟨ypc, y2.trans stack.symm, y27.trans w27⟩,
      by rw [ym]; exact stream, ?_⟩
  rw [ym]
  have wide : GoEffect p writerAssert H sp [(s.regs 11, 120), (s.regs 2 + 8, 16), (sp, 40)] fee
      s.mem w.mem := by
    have a := (e1.mono (qs := [(s.regs 11, 120), (s.regs 2 + 8, 16), (sp, 40)]) fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .tail _ (.tail _ (.head _)), 0, zero.symm, (by decide : 0 + 8 ≤ 40)⟩
      exact ⟨_, .tail _ (.head _), 0, by rw [stack]; simp only [word, BitVec.add_assoc]; rfl,
        (by decide : 0 + 16 ≤ 16)⟩).trans (e2.mono fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.tail _ (.head _)), 8, rfl, (by decide : 8 + 32 ≤ 40)⟩)
    rwa [Nat.zero_add] at a
  rw [base] at wide
  refine f.lift (k := 40) (by dsimp only; omega) wide fun r one => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact .inr ⟨_, .head _, .refl _⟩
  · exact .inr ⟨_, .tail _ (.head _), .refl _⟩
  exact .inl (.refl _)

end BtcLean.Impl.ISA.RV64.SegwitOutput
