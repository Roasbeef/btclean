import BtcLean.Impl.ISA.RV64.ExecuteOverReturn
import BtcLean.Impl.ISA.RV64.ScriptHashEnd
import BtcLean.Impl.ISA.RV64.ScriptHashFinal
import BtcLean.Impl.ISA.RV64.ScriptHashJudge

/-!
  # A P2SH spend with the wrong redeem script on RV64

  Checked claims:
  * If the locking script leaves false, Step calls the check of the result
    before it looks at the redeem script, and the check pops false.
  * Every run then returns an error to the caller of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word}
  {old g vm pair main ra data cap buf icap sp back : Word} {item bytes : List UInt8}
  {depth d ordinal count : Nat} {t : State}

/-- Step forwards the error of the check after the locking script. -/
theorem leaveMiss (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (fail : r 10 = btcdRV64ErrorITabBase)
    (top : r 2 = sp) (saved : readLE m sp 8 = back) (even : back &&& ~~~1 = back)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64EngineStepBase + 422, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 256 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [fail, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  simpa [fail, link] using even

/-- The check after a locking script that left `item`. -/
theorem missPop (f : GoFrame p H a g I m m) (own : GoOwned p H a I vm 440 m)
    (align : vm.toNat % 8 = 0) (items : GoOwned p H a I main (24 * 1003) m)
    (mainAligned : main.toNat % 8 = 0) (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 208 ≤ a.depth) (slots : 296 ≤ a.top) (tools : Tools p I m)
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + 264) 8 = vm)
    (index : readLE m (vm + 152) 8 = 1 ∧ readLE m (vm + 136) 8 = 2)
    (marked : readLE m (vm + 82) 1 = 1)
    (untapped : readLE m (vm + 424) 8 = 0) (bound : d + 1 ≤ 1000)
    (stack : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (last : SliceAt m (StackPush.slot main d) buf (word item.length) icap)
    (result : Span I buf item.length ∧ Span p.readable buf item.length)
    (view : ∀ j (hj : j < item.length), m (buf + word j) = item[j].toBitVec)
    (limit : item.length < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 282 ∧ t.regs 2 = a.sp - word 48 ∧
      t.regs 27 = g ∧ t.regs 10 = (if Script.castToBool item then 1 else 0) ∧ t.regs 11 = 0 ∧
      readLE t.mem (a.sp - word 48) 8 = btcdRV64EngineStepBase + 422 ∧
      GoFrame p H a g I m t.mem ∧ H.Grown 0 m t.mem ∧
      ∀ off, off + 8 ≤ 296 → readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8 := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have down (k : Nat) : a.sp - word k + word k = a.sp := BitVec.sub_add_cancel _ _
  have aligned := f.aligned
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
  have under {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 208) 208 b k := belowFrame f.held span (by omega) (by omega)
  refine follow (checkCall tools.step.2.2 tools.step.1 (code tools.step.2.1) read aligned own.read
    own.write align top saved index.1 marked) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link1, sp1, g1, a10, a11, mem1⟩
  dsimp only at at1 link1 sp1 g1 a10 a11 mem1
  subst pc
  have writes1 : Framed m m1 vm 440 := by
    rw [mem1]
    exact Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
      fun _ _ _ => rfl))
  obtain ⟨f1, own1⟩ := f.wrote own writes1
  have low208 := f.held.low (k := 208) (n := 208) f.held.write (by omega) (by omega)
  have view208 := f.held.low (k := 208) (n := 208) f.held.read (by omega) (by omega)
  have align1 : (a.sp - word 208).toNat % 8 = 0 := by rw [base 208 (by omega)]; omega
  have rowFits : 24 * d + 24 ≤ 24 * 1003 := by omega
  have row := items.read.field (24 * d) 24 rowFits
  have rowOff := items.off.field (24 * d) 24 rowFits
  have rowGap : DisjointRead vm 440 (StackPush.slot main d) 24 :=
    apart.flip.field (24 * d) 24 rowFits
  have rowAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have engine1 : SliceAt m1 (vm + 288) main (word (d + 1)) 1003 ∧ readLE m1 (vm + 152) 8 = 2 ∧
      readLE m1 (vm + 136) 8 = 2 ∧ readLE m1 (vm + 424) 8 = 0 := by
    rw [mem1]
    simp only [SliceAt, BitVec.add_assoc] at stack ⊢
    simp (disch := decide) only [checking, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight]
    exact ⟨stack, trivial, index.2, untapped⟩
  have last1 : SliceAt m1 (StackPush.slot main d) buf (word item.length) icap :=
    ⟨(writes1 _ _ (rowGap.field 0 8 (by decide))).trans last.1,
      (writes1 _ _ (rowGap.field 8 8 (by decide))).trans last.2.1,
      (writes1 _ _ (rowGap.field 16 8 (by decide))).trans last.2.2⟩
  have guard1 : (readLE m1 (r1 27 + 16) 8).toNat < (a.sp - word 208 + 128).toNat := by
    rw [g1, thread, f1.read f.guard.2.2, BitVec.toNat_add, base 208 (by omega)]
    have := f.bound
    have := a.sp.isLt
    change _ < (a.sp.toNat - 208 + 128) % 2 ^ 64
    omega
  refine follow (conditionPop (w := a.sp - word 208) (d := d) (main := main) (buf := buf)
    (cap := icap) (item := item) (tools.check.now f1) tools.check.1 (under (off tools.check.2.1))
    (tools.pop.now f1) tools.pop.1 (under (off tools.pop.2.1)) (tools.nip.now f1) tools.nip.1
    (under (off tools.nip.2.1)) low208 view208 align1
    (sp1.trans (down 208).symm) ?_ ?_ ?_ guard1 own.read own.write align (under own.off) a10 a11
    ⟨engine1.2.1, engine1.2.2.1⟩ engine1.2.2.2 bound engine1.1 row rowAligned (under rowOff) last1
    result.2 limit (under (off result.1)) (code result.1)
    fun j hj => (f1.same _ (result.1.2 j hj)).trans (view j hj)) ?_
  · rw [base 208 (by omega)]
    have := a.sp.isLt
    omega
  · rw [g1, thread]
    exact ⟨f.guard.1, f.guard.2.1⟩
  · rw [g1, thread]
    exact under (off f.guard.2.2)
  rintro ⟨pc, r2, m2⟩ ⟨at2, sp2, g2, b10, b11, mem2⟩
  dsimp only at at2 sp2 g2 b10 b11 mem2
  subst pc
  have keep2 {b : Word} {k : Nat} (frame : DisjointRead (a.sp - word 208) 208 b k)
      (length : DisjointRead (vm + 296) 8 b k) : readLE m2 b k = readLE m1 b k := by
    rw [mem2]
    exact popped_read frame length ..
  have outer2 (x : Word) (away : a.Off x) (far : 440 ≤ (x - vm).toNat) : m2 x = m1 x :=
    byte_of_read (keep2 (at_byte (f.held.off_low away (k := 208) (by omega) (by omega)))
      ((at_byte far).storeField 296 8 (by decide)))
  obtain ⟨f2, grown2⟩ := f1.quiet
    (fun x mine => outer2 x (f.held.records x mine) (own.records mine))
    fun x mem => outer2 x (f.off x mem) (own.apart x mem)
  have frameEngine : DisjointRead a.sp 296 vm 440 := by
    simpa [word] using own.frame f (off := 0) (l := 296) (by omega)
  have upper (off : Nat) (fits : off + 8 ≤ 296) :
      DisjointRead (a.sp - word 208) 208 (a.sp + word off) 8 := by
    have := read.1
    intro i hi
    rw [BitVec.toNat_sub, base 208 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have low48 : a.sp - word 208 + 160 = a.sp - word 48 := by
    simp only [word]
    bv_omega
  refine ⟨_, .refl, rfl, sp2.trans low48, g2.trans (g1.trans thread), b10, b11, ?_, f2, ?_,
    fun off fits => ?_⟩
  · rw [← low48, mem2, popped_link (under own.off), link1]
  · simpa using (wrote_grown f own writes1).trans grown2
  · have gap := frameEngine.flip.field off 8 fits
    exact (keep2 (upper off fits) (gap.storeField 296 8 (by decide))).trans (writes1 _ _ gap)

/-- From the end of the locking script with a false result to the caller of
Execute. -/
theorem missRun {ptr : Word} (boxes : Boxes p lib H)
    (w : World p H I t.mem old g vm pair main depth) (tools : Tools p I t.mem)
    (script : ParseInput p I t.mem old g data cap bytes) (small : bytes.length ≤ 10000)
    (bound : d + 1 ≤ 1000) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (after : PushAfter (fun x => I x ∨ H.records x) t.mem old vm main ra g data 1 bytes
      bytes.length cap.toNat (d + 1) ordinal count t)
    (marked : readLE t.mem (vm + 82) 1 = 1) (even : ra &&& ~~~1 = ra)
    (top : SliceAt t.mem (StackPush.slot main d) ptr 0 0)
    (room : H.charge 24 + H.charge 24 ≤ H.room t.mem)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g → u.regs 10 ≠ 0 →
      (∀ x, I x → u.mem x = t.mem x) → Served p lib post u) :
    Served p lib post t := by
  refine endRun boxes w tools script small bound apart after (by omega) fun u ended => ?_
  obtain ⟨at_, stack, thread, world, frame, grown, engine, items, slots⟩ := ended
  obtain ⟨pc, r1, m1⟩ := u
  dsimp only at at_ stack thread world frame grown engine items slots
  subst pc
  have tools1 := tools.after frame fun _ => id
  have left := grown.room
  obtain ⟨f152, f136, f424, f360, f312, f328⟩ := after.fields
  obtain ⟨c0, c256, c264, c280, c288⟩ := after.calls
  have field (off k : Nat) (fits : off + k ≤ 440) (gap : off + k ≤ 160 ∨ 168 ≤ off) :=
    engine off k fits gap
  have row (o : Nat) (fits : o + 8 ≤ 24) :
      readLE m1 (StackPush.slot main d + word o) 8 =
        readLE t.mem (StackPush.slot main d + word o) 8 := by
    have h := items (24 * d + o) 8 (by omega)
    rwa [show main + word (24 * d + o) = StackPush.slot main d + word o by
      rw [StackPush.slot, word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  have none_ (P : Word → Prop) : Span P ptr 0 :=
    ⟨by have := ptr.isLt; omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have deep := world.deep
  refine Served.block (missPop (a := ⟨base old, depth, 392⟩) (item := []) (buf := ptr) (icap := 0)
    world.frame world.engine aligned.1 world.items aligned.2 apart (by dsimp only; omega)
    (by dsimp only; decide) tools1 stack thread ((slots 264 (by decide)).trans c264)
    ⟨(field 152 8 (by decide) (by decide)).trans f152,
      (field 136 8 (by decide) (by decide)).trans f136⟩
    ((field 82 1 (by decide) (by decide)).trans marked)
    ((field 424 8 (by decide) (by decide)).trans f424) bound (by
      have h0 := field 288 8 (by decide) (by decide)
      have h1 := field 296 8 (by decide) (by decide)
      have h2 := field 304 8 (by decide) (by decide)
      have h := after.header
      simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact ⟨h0.trans h.1, h1.trans h.2.1, h2.trans h.2.2⟩)
    ⟨(row 0 (by decide)).trans top.1, (row 8 (by decide)).trans top.2.1,
      (row 16 (by decide)).trans top.2.2⟩ ⟨none_ _, none_ _⟩
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (by decide)) ?_
  rintro ⟨pc, r2, m2⟩ ⟨at2, sp2, g2, no, nil, link, frame2, grown2, slots2⟩
  dsimp only at at2 sp2 g2 no nil link frame2 grown2 slots2
  subst pc
  have tools2 := tools1.after frame2 fun _ => id
  have left2 := grown2.room
  have w2 := world.after frame2 grown2 (script.rebase frame.same fun _ => id)
  refine falseRun (a := ⟨base old, depth, 0⟩) boxes
    (w2.frame.enter (d := depth) (top := 0) le_rfl (Nat.zero_le _)) (by dsimp only; omega)
    tools2.check tools2.boxJump tools2.box tools2.error sp2 g2 no nil link (by decide) (by omega)
    fun v vpc vsp vg tab step => ?_
  have slot (off : Nat) (fits : off + 8 ≤ 392) :=
    frameKept (a := ⟨base old, depth, 392⟩) w2.frame step (Nat.zero_le _) fits
  have wide := StackArea.Step.widen (a := ⟨base old, depth, 392⟩) step w2.frame.held
    (Nat.zero_le _)
  have frame3 := GoFrame.stepped w2.frame wide
  have w3 := w2.after frame3 wide.grown
    ((script.rebase frame.same fun _ => id).rebase frame2.same fun _ => id)
  have frameRead := front (w3.frame.held.base w3.frame.held.read) (k := 296) (by dsimp only; omega)
  obtain ⟨pc, r3, m3⟩ := v
  dsimp only at vpc vsp vg tab step slot frame3 w3
  subst pc
  have words (off : Nat) (fits : off + 8 ≤ 296) :
      readLE m3 (base old + word off) 8 = readLE t.mem (base old + word off) 8 :=
    (slot off (by omega)).trans ((slots2 off fits).trans (slots off (by omega)))
  have access (off : Nat) (fits : off + 8 ≤ 296) (even : off % 8 = 0) :
      DataAccess p.readable (base old + word off) 8 := w3.frame.load (by dsimp only; omega) even
  have images := w3.env.images
  have access0 := access 0 (by decide) (by decide)
  have words0 := words 0 (by decide)
  simp only [show base old + word 0 = base old from BitVec.add_zero _] at access0 words0
  have c0' : readLE t.mem (base old) 8 = btcdRV64ExecuteLoopBase + 40 := by simpa using c0
  obtain ⟨_, ⟨pc, r4, m4⟩, path4, -, last4, pc4, sp4, g4, mem4, tag4, -⟩ :=
    leaveMiss (r := r3) (tools2.step.now frame3) tools2.step.1 tab vsp (words0.trans c0')
      (by decide) access0
  dsimp only at pc4 sp4 g4 mem4 tag4
  subst pc m4
  obtain ⟨_, ⟨pc, r5, m5⟩, path5, -, last5, pc5, sp5, g5, mem5, tag5, -⟩ :=
    leaveLoopError (r := r4) images.loop.1 images.loop.2.1 tag4 sp4
      ((words 256 (by decide)).trans c256) (by decide) (access 256 (by decide) (by decide))
  dsimp only at pc5 sp5 g5 mem5 tag5
  subst pc m5
  rw [BitVec.add_assoc] at sp5
  obtain ⟨_, u, path6, -, last6, pc6, sp6, g6, mem6, tag6, -⟩ :=
    leaveWrapper (r := r5) images.wrapper.1 images.wrapper.2.1 sp5
      ((words 280 (by decide)).trans c280) even (access 280 (by decide) (by decide))
  rw [BitVec.add_assoc, show (256 : Word) + 24 + 16 = 296 from rfl, caller] at sp6
  refine .code ((path4.tail last4).trans ((path5.tail last5).trans (path6.tail last6)))
    (next u pc6 sp6 (g6.trans (g5.trans (g4.trans vg))) (by rw [tag6, tag5]; decide)
      fun x mem => ?_)
  rw [mem6]
  exact (frame3.same x mem).trans ((frame2.same x mem).trans (frame.same x mem))

end BtcLean.Impl.ISA.RV64.ScriptHash
