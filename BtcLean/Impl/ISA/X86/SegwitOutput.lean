import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.HashDriverRun
import BtcLean.Impl.ISA.X86.WireRuns

/-!
  # The closure that hashes one output on x86-64

  For the hash type SINGLE the BIP143 serializer passes a second closure to
  DoubleHashRaw. The closure captures the transaction and the index, and it
  writes the output at the index with wire.WriteTxOut.

  Checked claims:
  * For every index of an output the closure serializes this output.
-/

namespace BtcLean.Impl.ISA.X86.SegwitOutput

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The entry of the closure. -/
local notation "fn" => btcdAMD64WitnessSingleOutputFuncBase

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g c tx x row : Word}
  {depth e fee i : Nat} {I : Word → Prop} {start m : Memory} {s : State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The frame after the prologue. The arguments go to the slots of the
caller. -/
private def spilled (m : Memory) (sp bp tab d : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 32) bp) (sp + 48) tab) (sp + 56) d

/-- A field of the frame can be written. -/
private theorem grant (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 64⟩ g I start m)
    (off : Nat) (fits : off + 8 ≤ 64) : UserSpan p.writable (sp + word off) 8 :=
  user.write (f.held.high f.held.write fits)

/-- The prologue saves the frame pointer and the arguments. -/
private theorem prologue (code : Linked p I start (fn, btcdAMD64WitnessSingleOutputFunc))
    (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 64⟩ g I start s.mem)
    (run : Runs fn (sp + 40) g s) (guard : (readLE s.mem (g + 16) 8).toNat < (sp + 40).toNat) :
    CheckedArrives p s (fun t => Runs (fn + 24) sp g t ∧ t.regs 2 = s.regs 2 ∧
      t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧
      t.mem = spilled s.mem sp (s.regs 5) (s.regs 0) (s.regs 3)) := by
  have text := code.now f
  have ex := code.1
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  refine ⟨user.read f.guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above guard)]
  have keep {q : Memory} {a w pc : Word} {r : Nat → Word} {fl : Flags} {fs : Word}
      {post : State → Prop} (text : Mapped fn btcdAMD64WitnessSingleOutputFunc q)
      (access : UserSpan p.writable a 8)
      (next : Mapped fn btcdAMD64WitnessSingleOutputFunc (storeLE 8 q a w) →
        CheckedArrives p ⟨pc, r, fl, storeLE 8 q a w, fs⟩ post) :
      UserSpan p.writable a 8 ∧ CheckedArrives p ⟨pc, r, fl, storeLE 8 q a w, fs⟩ post :=
    ⟨access, next (text.afterStore 8 w (Execute.missesText access ex))⟩
  have bp : sp + 40 - 8 = sp + 32 := by bv_decide
  have down : sp + 32 - 32 = sp := by bv_decide
  x86_block text
  simp only [run.stack, bp]
  refine keep text (grant user f 32 (by decide)) fun text => ?_
  x86_block text
  simp only [zeroAdd, down]
  refine keep text (grant user f 48 (by decide)) fun text => ?_
  x86_block text 24
  simp only [zeroAdd]
  exact ⟨grant user f 56 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl⟩

/-- The closure loads the output and enters WriteTxOut. -/
private theorem enter (code : Linked p I start (fn, btcdAMD64WitnessSingleOutputFunc))
    (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 64⟩ g I start s.mem) (deep : 8 ≤ depth)
    (run : Runs (fn + 24) sp g s) (closure : s.regs 2 = c)
    (txRead : UserSpan p.readable (c + 8) 8) (indexRead : UserSpan p.readable (c + 16) 8)
    (txAt : readLE s.mem (c + 8) 8 = tx) (indexAt : readLE s.mem (c + 16) 8 = x)
    (count : UserSpan p.readable (tx + 40) 8) (table : UserSpan p.readable (tx + 32) 8)
    (entry : UserSpan p.readable (readLE s.mem (tx + 32) 8 + x <<< 3) 8)
    (inside : x.toNat < (readLE s.mem (tx + 40) 8).toNat)
    (rowAt : readLE s.mem (readLE s.mem (tx + 32) 8 + x <<< 3) 8 = row) :
    CheckedArrives p s (fun t => Enters btcdAMD64WriteTxOutBase (fn + 58) sp g s.mem t ∧
      t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧ t.regs 1 = 0 ∧ t.regs 7 = 0 ∧
      t.regs 6 = row) := by
  have text := code.now f
  have ex := code.1
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zeroAdd, closure, txAt, indexAt]
  refine ⟨indexRead, txRead, count, ?_⟩
  have above : ¬(decide ((readLE s.mem (tx + 40) 8).toNat < x.toNat) ||
      readLE s.mem (tx + 40) 8 == x) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
    exact ⟨by omega, fun eq => by rw [eq] at inside; omega⟩
  rw [ite_eq_right above]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, rowAt]
  exact ⟨table, entry, user.write (f.held.low (k := 8) (n := 8) f.held.write deep
    (by dsimp only; omega)),
    by dsimp only; decide, _, .refl, ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The closure returns without an error. -/
private theorem leave (code : Linked p I start (fn, btcdAMD64WitnessSingleOutputFunc))
    (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 64⟩ g I start s.mem)
    (run : Runs (fn + 58) sp g s) (saved : readLE s.mem (sp + 40) 8 = x)
    (canonical : x.toNat < 2 ^ 47) :
    CheckedArrives p s (fun t => Runs x (sp + 48) g t ∧ t.mem = s.mem) := by
  have text := code.now f
  have ex := code.1
  dsimp only at text ex
  have read (off : Nat) (fits : off + 8 ≤ 64) : UserSpan p.readable (sp + word off) 8 :=
    user.read (f.held.high f.held.read fits)
  refine from_pc run.pc ?_
  x86_block text
  simp only [run.stack]
  exact ⟨read 32 (by decide), read 40 (by decide), by erw [saved]; exact canonical,
    ⟨saved, rfl, run.thread, run.low, run.high⟩⟩

/-- The code that the closure runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(fn, btcdAMD64WitnessSingleOutputFunc), (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut)]

/-- The closure serializes the output at its index. -/
theorem serializes (code : ∀ t ∈ texts, Linked p I start t) (user : Canonical p)
    (wire : WireRuns p lib H e fee I start) (deep : e + 48 ≤ depth)
    (captured : Span p.readable c 24 ∧ Span I c 24)
    (txAt : readLE start (c + 8) 8 = tx) (indexAt : readLE start (c + 16) 8 = word i)
    (spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx) (lined : TxRead.Aligned start tx)
    (inside : i < TxRead.count start (tx + 32))
    (short : TxRead.count start (TxRead.entry start (tx + 32) i + 8) < 2 ^ 60)
    (full : TxRead.count start (TxRead.entry start (tx + 32) i + 8) ≤
        (readLE start (TxRead.entry start (tx + 32) i + 24) 8).toNat ∧
      (readLE start (TxRead.entry start (tx + 32) i + 24) 8).toNat < 2 ^ 63) :
    HashDriver.Serializes p lib H depth fee I start fn c
      (Codec.encode (TxRead.output start (TxRead.entry start (tx + 32) i))) := by
  intro s run closure canonical f table cached sink room
  have low := f.held.deep
  have bound := f.bound
  dsimp only at low bound
  obtain ⟨sp, base⟩ : ∃ sp, sp = s.regs 4 - word 40 := ⟨_, rfl⟩
  have num : sp.toNat = (s.regs 4).toNat - 40 := by rw [base]; exact StackArea.below_nat (by omega)
  have stack : s.regs 4 = sp + 40 := by rw [base]; exact (BitVec.sub_add_cancel _ _).symm
  have frame : GoFrame p H ⟨sp, depth - 40, 64⟩ (s.regs 14) I start s.mem := by
    rw [base]
    exact f.callee (k := 40) (d := depth - 40) (top := 64) (by dsimp only; omega)
      (by decide : 64 ≤ 40 + 24) rfl
  have owned : GoSink p H ⟨sp, depth - 40, 64⟩ I (s.regs 3) [] s.mem := by
    refine ⟨?_, sink.aligned, sink.stream⟩
    rw [base]
    exact sink.toGoOwned.callee f (k := 40) (d := depth - 40) (top := 64) (by dsimp only; omega)
      (by decide : 64 ≤ 40 + 24)
  have first := code _ (.head _)
  have run' : Runs fn (sp + 40) (s.regs 14) s := by rw [← stack]; exact run
  refine .block (prologue first user frame run' (by
    rw [frame.read frame.guard.2.2, ← stack]
    omega)) fun t ⟨tr, t2, t0, t3, tm⟩ => ?_
  have writes : Changes [(sp, 40), (sp + 48, 16)] s.mem t.mem := by
    rw [tm]
    exact ((Changes.store (off := 32) (.head _) (by decide) rfl _ _).trans
      (.store (off := 0) (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm _ _)).trans
        (.store (off := 8) (.tail _ (.head _)) (by decide) (by rw [BitVec.add_assoc]; rfl) _ _)
  have outside {x : Word} (off : (StackArea.mk sp (depth - 40) 64).Off x) :
      Outside [(sp, 40), (sp + 48, 16)] x := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.held.off_base off (by decide : 40 ≤ 64)
    exact frame.held.off_high off (off := 48) (by decide : 48 + 16 ≤ 64)
  have e1 : GoEffect p writerAssert H sp [(sp, 40), (sp + 48, 16)] 0 s.mem t.mem :=
    .changes writes fun x mine => outside (frame.held.records x mine)
  have f1 := frame.after e1 fun x mem => outside (frame.off x mem)
  have o1 := owned.after e1 fun r mem i hi =>
    outside (owned.off.2 i hi) r mem
  have header (off : Nat) (fits : off + 8 ≤ 64) :
      UserSpan p.readable (tx + word off) 8 ∧ Span I (tx + word off) 8 := by
    have span := spans.header.field off 8 fits
    exact ⟨user.read (span.mono fun _ h => h.1), span.mono fun _ h => h.2⟩
  have small : i < 2 ^ 61 := by have := spans.outs.1; omega
  have shift : (word i) <<< 3 = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have slot := spans.outs.field (8 * i) 8 (by omega)
  have tableAt := f1.read (header 32 (by decide)).2
  have countAt := f1.read (header 40 (by decide)).2
  have some' : 8 ≤ depth - 40 := by omega
  refine .block (enter (c := c) (tx := tx) (x := word i)
    (row := TxRead.entry start (tx + 32) i) first user f1 some' tr (t2.trans closure)
    (user.read (captured.1.field 8 8 (by decide))) (user.read (captured.1.field 16 8 (by decide)))
    ((f1.read (captured.2.field 8 8 (by decide))).trans txAt)
    ((f1.read (captured.2.field 16 8 (by decide))).trans indexAt)
    (header 40 (by decide)).1 (header 32 (by decide)).1 ?_ ?_ ?_)
    fun u ⟨at_, u0, u3, u1, u7, u6⟩ => ?_
  · rw [shift, show readLE t.mem (tx + 32) 8 = _ from tableAt]
    exact user.read (slot.mono fun _ h => h.1)
  · rw [show readLE t.mem (tx + 40) 8 = _ from countAt, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rwa [TxRead.count, BitVec.add_assoc] at inside
  · rw [shift, show readLE t.mem (tx + 32) 8 = _ from tableAt]
    exact f1.read (slot.mono fun _ h => h.2)
  rw [t0] at u0
  rw [t3] at u3
  obtain ⟨row, rowIs⟩ : ∃ row, row = TxRead.entry start (tx + 32) i := ⟨_, rfl⟩
  rw [← rowIs] at u6 short full ⊢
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
  have e0 := e1.trans (at_.hidden f1 some' |>.mono (qs := [(sp, 40), (sp + 48, 16)])
    fun _ mem => by cases mem)
  have f0 := at_.frame f1 some'
  have ptrAt : readLE u.mem (row + 8) 8 = readLE start (row + 8) 8 :=
    f0.read ((record.field 8 8 (by decide)).mono fun _ h => h.2)
  have capAt : readLE u.mem (row + 24) 8 = readLE start (row + 24) 8 :=
    f0.read ((record.field 24 8 (by decide)).mono fun _ h => h.2)
  have lenAt : TxRead.count u.mem (row + 8) = TxRead.count start (row + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (f0.read ((record.field 16 8 (by decide)).mono fun _ h => h.2))
  have same : TxRead.output u.mem row = TxRead.output start row :=
    TxRead.output_kept (fun x h => f0.same x h.2) record lock
  have source {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Source p H ⟨sp, depth - 40, 64⟩ t.mem b n :=
    .input f1 (span.mono fun _ h => h.1) (span.mono fun _ h => h.2)
  have apart {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Clear [(s.regs 3, 120)] b n := .single fun j hj => sink.apart _ (span.2 j hj).2
  have target := code (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut) (.tail _ (.head _))
  have deep' : 8 + e ≤ depth - 40 := by omega
  refine (wire.output I start [] u (fun _ => id) (fun _ _ => rfl)
    (at_.enter f1 target deep' (by decide : 40 ≤ 8 + 64) (by decide))
    (by rw [u0]; exact e0.tables _ table)
    (by rw [u3]; exact at_.sink f1 deep' (by decide : 40 ≤ 8 + 64) o1)
    (by
      rw [u6]
      change 0 + (List.ofFn _).length < _
      rw [List.length_ofFn]
      change 0 + TxRead.count u.mem (row + 8) < _
      omega) u1 u7 (by rw [u6]; exact fine)
    (by rw [u6]; exact at_.source f1 deep' (by decide : 40 ≤ 8 + 64) (source record))
    (by rw [u3, u6]; exact apart record)
    (by rw [u6, ptrAt, lenAt]; exact at_.source f1 deep' (by decide : 40 ≤ 8 + 64) (source lock))
    (by rw [u3, u6, ptrAt, lenAt]; exact apart lock)
    (by rw [u6, capAt, lenAt]; exact full) (by have := e0.grown.room; omega)).bind
    fun w ⟨back, _, stream, e2⟩ => ?_
  have e2 := at_.effect (qs := [(s.regs 3, 120), (sp, 32)]) f1 some' e2 fun r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact .inr ⟨_, .head _, by rw [u3]; exact .refl _⟩
    exact .inr ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩
  rw [u3, u6, same] at stream
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have spare2 : ∀ x, I x → Outside [(s.regs 3, 120), (sp, 32)] x := fun x mem r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact sink.apart x mem
    have a := f1.spare (l := 0) (n := 32) (by decide : 0 + 32 ≤ 64) x mem
    dsimp only at a
    rwa [zero] at a
  have f2 := f1.after e2 spare2
  have keep : readLE w.mem (sp + word 40) 8 = readLE t.mem (sp + word 40) 8 := by
    refine e2.read (f1.slot (off := 40) (k := 8) (by decide : 40 + 8 ≤ 64)) fun r one => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact (o1.toGoOwned.frame f1 (off := 40) (l := 8) (by decide : 40 + 8 ≤ 64)).flip
    have a := f1.clear (l := 0) (n := 32) (off := 40) (k := 8) (by decide)
      (by decide : 40 + 8 ≤ 64) (by decide : 0 + 32 ≤ 64)
    dsimp only at a
    rwa [zero] at a
  have link : readLE t.mem (sp + word 40) 8 = readLE s.mem (s.regs 4) 8 := by
    have gap (l : Nat) (gap : l + 8 ≤ 40 ∨ 40 + 8 ≤ l) (fits : l + 8 ≤ 64) :=
      frame.clear (l := l) (n := 8) (off := 40) (k := 8) gap (by decide : 40 + 8 ≤ 64) fits
    rw [tm, spilled, stack]
    exact ((gap 56 (by decide) (by decide)).read_store _ _).trans
      (((gap 48 (by decide) (by decide)).read_store _ _).trans
        ((gap 32 (by decide) (by decide)).read_store _ _))
  refine Served.block (leave first user f2 (at_.back back) (keep.trans link) canonical)
    fun y ⟨yr, ym⟩ => .done ⟨?_, by rw [ym]; exact stream, ?_⟩
  · unfold Back
    rw [show s.regs 4 + 8 = sp + 48 by rw [stack, BitVec.add_assoc]; rfl]
    exact yr
  rw [ym]
  have wide : GoEffect p writerAssert H sp [(s.regs 3, 120), (s.regs 4 + 8, 16), (sp, 40)] fee
      s.mem w.mem := by
    have a := (e1.mono (qs := [(s.regs 3, 120), (s.regs 4 + 8, 16), (sp, 40)]) fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
      exact ⟨_, .tail _ (.head _), 0, by rw [stack]; simp only [word, BitVec.add_assoc]; rfl,
        (by decide : 0 + 16 ≤ 16)⟩).trans (e2.mono fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.tail _ (.head _)), 0, zero.symm, (by decide : 0 + 32 ≤ 40)⟩)
    rwa [Nat.zero_add] at a
  rw [base] at wide
  refine f.lift (k := 40) (by dsimp only; omega) wide fun r one => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact .inr ⟨_, .head _, .refl _⟩
  · exact .inr ⟨_, .tail _ (.head _), .refl _⟩
  exact .inl (.refl _)

end BtcLean.Impl.ISA.X86.SegwitOutput
