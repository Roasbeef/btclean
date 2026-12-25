import BtcLean.Impl.ISA.RV64.LoopFail
import BtcLean.Impl.ISA.RV64.ParseServed
import BtcLean.Impl.ISA.RV64.ParseWrongFrame

/-!
  # A call to checkScriptParses for a script that does not parse on RV64

  The tokenizer stops at the first push without enough bytes. It joins a
  message from four strings and converts the error to an interface value. These
  two runtime calls are the only ones on the whole path. checkScriptParses
  returns the error to its caller.

  Checked claims:
  * If the script does not parse, then every run returns an error that is not
    nil.
  * It changes only the unused stack, the first bytes of the argument space and
    the heap.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.RV64.Loop BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (HasError InData Names PushFailure record rvData word)

set_option maxRecDepth 32768

/-- The code that checkScriptParses needs, also for a script that does not
parse. -/
structure ParseCode (G : Ground) (lib : Library) : Prop where
  /-- checkScriptParses. -/
  parser : Linked G.p G.I G.start (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses)
  /-- The tokenizer. -/
  next : Linked G.p G.I G.start (btcdRV64NextBase, btcdRV64Next)
  /-- Its trampoline to the concatenation of four strings. -/
  jump : Linked G.p G.I G.start
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline)
  /-- The records of the opcodes. -/
  table : ISA.Loop.OpTable G.p G.I btcdRV64OpcodesBase G.start
  /-- The write barrier is off. -/
  barrier : Span G.I btcdRV64Barrier 4 ∧ DataAccess G.p.readable btcdRV64Barrier 4 ∧
    readLE G.start btcdRV64Barrier 4 = 0
  /-- The code and the runtime calls for a script error. -/
  errors : ErrorCode G lib

variable {G : Ground} {lib : Library} {a : StackArea} {post : State → Prop}
  {r : Nat → Word} {data cap link : Word} {bytes : List UInt8} {fee : Nat} {op : UInt8}
  {why : PushFailure} {r2 : Nat → Word} {m2 : Memory} {sp : Word}

/-- The argument slots below the error value hold no input. -/
private theorem spares {u : Memory} (b : GoFrame G.p G.H ⟨sp, 0, 352⟩ G.g G.I G.start u) :
    ∀ x, G.I x → Outside [(sp + word 8, 96)] x := by
  intro x mem r one
  obtain rfl := List.mem_singleton.mp one
  exact b.spare (l := 8) (n := 96) (show 8 + 96 ≤ 352 by decide) x mem

/-- A push without enough bytes joins four strings. -/
private theorem joined (code : ParseCode G lib)
    (b2 : GoFrame G.p G.H ⟨sp, 0, 352⟩ G.g G.I G.start m2)
    (args : Next.ConcatArgs m2 sp G.g op why r2)
    (room : ∀ n ≤ 128, G.H.charge n ≤ G.H.room m2)
    (k : ∀ (r3 : Nat → Word) (m3 : Memory) (n : Nat), n ≤ 128 → r3 2 = sp → r3 27 = G.g →
      GoSpent G.H sp [(sp + word 8, 96)] (G.H.charge n) m2 m3 →
      Served G.p lib post ⟨Next.afterConcat why, r3, m3⟩) :
    Served G.p lib post ⟨btcdRV64ConcatString4Base, r2, m2⟩ := by
  obtain ⟨ra2, sp2, g2, buf, a1, n1, a2, n2, a3, n3, a4, n4⟩ := args
  have fixed := code.table.fixed op
  replace a2 := a2.trans (b2.read (b := record btcdRV64OpcodesBase op + 8)
    (fixed.field 8 8 (by decide)))
  replace n2 := n2.trans (b2.read (b := record btcdRV64OpcodesBase op + 16)
    (fixed.field 16 8 (by decide)))
  obtain ⟨data2, _, most⟩ := code.errors.names op
  have third : (r2 16).toNat ≤ 37 := by
    rw [n3]
    cases why <;> decide
  have total : fourSize r2 ≤ 128 := by
    rw [fourSize, n1, n2, n4]
    change (readLE G.start (record btcdRV64OpcodesBase op + 16) 8).toNat ≤ 22 at most
    change 7 + _ + _ + 13 ≤ 128
    omega
  have room2 := room _ total
  have loaded := code.errors.fourCode.now b2
  refine code.errors.four.enter (s := ⟨btcdRV64ConcatString4Base, r2, m2⟩)
    ⟨rfl, by exact loaded, ?_, by exact buf, ?_, ?_, ?_, ?_⟩ (by exact room2)
    fun ⟨pc3, r3, m3⟩ ⟨at3, sp3, g3, grown3, kept3⟩ => ?_
  · dsimp only
    rw [ra2]
    cases why <;> decide +kernel
  · dsimp only
    rw [a1, n1]
    exact InData.span (segment := rvData) (by unfold InData; decide +kernel) code.errors.data
  · dsimp only
    rw [a2, n2]
    exact data2.span code.errors.data
  · dsimp only
    rw [a3, n3]
    cases why <;> exact InData.span (segment := rvData) (by unfold InData; decide +kernel)
      code.errors.data
  · dsimp only
    rw [a4, n4]
    exact InData.span (segment := rvData) (by unfold InData; decide +kernel) code.errors.data
  dsimp only at at3 sp3 g3 grown3 kept3
  subst at3
  rw [sp2] at sp3 kept3
  rw [ra2]
  have spent3 : GoSpent G.H sp [(sp + word 8, 96)]
      (G.H.charge (fourSize r2)) m2 m3 :=
    ⟨grown3, fun x safe off => kept3 x safe (le_trans (show 72 ≤ 96 by decide) (off _ (.head _)))⟩
  exact k r3 m3 _ total sp3 (g3.trans g2) spent3

/-- The tokenizer converts the error to an interface value. -/
private theorem boxed (code : ParseCode G lib) {r3 : Nat → Word} {m3 : Memory}
    (b3 : GoFrame G.p G.H ⟨sp, 0, 352⟩ G.g G.I G.start m3) (floor : G.H.floor ≤ sp.toNat)
    (sp3 : r3 2 = sp) (g3 : r3 27 = G.g) (rich : G.H.charge 24 ≤ G.H.room m3)
    (k : ∀ (r5 : Nat → Word) (m5 : Memory), r5 2 = sp → r5 27 = G.g →
      GoSpent G.H sp [(sp + word 8, 96)] (G.H.charge 24) m3 m5 →
      Served G.p lib post ⟨Next.afterBox why, r5, m5⟩) :
    Served G.p lib post ⟨Next.afterConcat why, r3, m3⟩ := by
  have area := front (k := 104) (b3.held.base b3.held.write) (show 104 ≤ 352 by decide)
  have text3 := b3.text (k := 104) code.next.2.1 (show 104 ≤ 352 by decide)
  have stub3 := b3.text (k := 104) code.errors.box.jump.2.1 (show 104 ≤ 352 by decide)
  dsimp only at area text3 stub3
  rw [← sp3] at area text3 stub3
  have next3 := code.next.now b3
  have jump3 := code.errors.box.jump.now b3
  refine .block (Next.checked_box r3 m3 why code.next.1 code.errors.box.jump.1 area
    (by rw [sp3]; exact b3.aligned) (by exact next3) text3 (by exact jump3) stub3)
    fun ⟨pc4, r4, m4⟩ ⟨at4, mem4, ra4, sp4, g4, type4, arg4, _⟩ => ?_
  dsimp only at at4 mem4 ra4 sp4 g4 type4 arg4
  subst at4
  rw [sp3] at mem4 sp4 arg4
  have spent4 : GoSpent G.H sp [(sp + word 8, 96)] 0 m3 m4 := by
    refine (b3.spend (l := 80) (n := 24) (show 80 + 24 ≤ 352 by decide) (.framed (by
      rw [mem4]
      exact Tokenizer.error_framed _ _ _ _) (.head _))).mono fun q one => ?_
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 72, by dsimp only; rw [BitVec.add_assoc]; rfl, show 72 + 24 ≤ 96 by decide⟩
  have b4 := spent4.frame b3 (spares b3)
  have room4 := spent4.grown.room
  have slot4 := b4.load (off := 80) (show 80 + 8 ≤ 352 by decide) (show 80 % 8 = 0 by decide)
  have value4 := b4.held.high (off := 80) (n := 24) b4.held.read (show 80 + 24 ≤ 352 by decide)
  have loaded := code.errors.box.conv.now b4
  have desc := code.errors.box.type.now b4
  have same : Tokenizer.errorType btcdRV64ErrorITab = btcdRV64ScriptErrorTypeBase := by
    decide +kernel
  rw [same] at type4
  refine code.errors.box.box.enter (s := ⟨btcdRV64ConvTBase, r4, m4⟩) {
    pc := rfl
    loaded := by exact loaded
    even := by dsimp only; rw [ra4]; cases why <;> decide +kernel
    type := by exact ⟨type4, desc⟩
    read := code.errors.box.type.1
    value := by
      dsimp only
      rw [arg4, show (80 : Word) = word 80 from rfl]
      exact ⟨slot4.1, value4⟩ }
    (by dsimp only; rw [sp4]; exact floor)
    (by dsimp only; omega) fun ⟨pc5, r5, m5⟩ at5 reply => ?_
  have stack5 := reply.stack
  have thread5 := reply.thread
  have kept5 := reply.kept
  dsimp only at at5 stack5 thread5 kept5
  rw [ra4] at at5
  rw [sp4] at stack5 kept5
  subst at5
  have spent5 : GoSpent G.H sp [(sp + word 8, 96)] (G.H.charge 24) m4 m5 :=
    ⟨reply.grown, fun x safe off => kept5 x safe
      (le_trans (show 16 ≤ 96 by decide) (off _ (.head _)))⟩
  have b5 := spent5.frame b4 (spares b4)
  exact k r5 m5 stack5 (thread5.trans (g4.trans g3))
    ((spent4.trans spent5).weaken (by omega))

/-- A push without enough bytes makes the two runtime calls. -/
theorem failedCalls (code : ParseCode G lib)
    (b2 : GoFrame G.p G.H ⟨sp, 0, 352⟩ G.g G.I G.start m2) (floor : G.H.floor ≤ sp.toNat)
    (args : Next.ConcatArgs m2 sp G.g op why r2)
    (pay : ∀ n ≤ 128, G.H.charge n + G.H.charge 24 ≤ fee) (rich : fee ≤ G.H.room m2)
    (k : ∀ (r5 : Nat → Word) (m5 : Memory), r5 2 = sp → r5 27 = G.g →
      GoSpent G.H sp [(sp + word 8, 96)] fee m2 m5 →
      Served G.p lib post ⟨Next.afterBox why, r5, m5⟩) :
    Served G.p lib post ⟨btcdRV64ConcatString4Base, r2, m2⟩ := by
  refine joined code b2 args (fun n le => by have := pay n le; omega)
    fun r3 m3 n le sp3 g3 spent3 => ?_
  have cost := pay n le
  have left := spent3.grown.room
  exact boxed code (spent3.frame b2 (spares b2)) floor sp3 g3 (by omega)
    fun r5 m5 sp5 g5 spent5 => k r5 m5 sp5 g5 ((spent3.trans spent5).weaken cost)

/-- Every run of checkScriptParses on a script that does not parse returns an
error. -/
theorem wrongRun (code : ParseCode G lib) (f : GoFrame G.p G.H a G.g G.I G.start G.start)
    (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top) (tables : Tables G.p G.I data bytes G.start)
    (ret : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = a.sp) (thread : r 27 = G.g)
    (version : r 10 = 0) (arg : r 11 = data) (len : r 12 = word bytes.length) (more : r 13 = cap)
    (script : Span G.I data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), G.start (data + word i) = bytes[i].toBitVec)
    (size : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap.toNat) (small : cap.toNat < 2 ^ 63)
    (wrong : ¬Spend.Parses bytes)
    (pay : ∀ n ≤ 128, G.H.charge n + G.H.charge 24 ≤ fee) (rich : fee ≤ G.H.room G.start)
    (k : ∀ t : State, t.pc = link → t.regs 2 = a.sp → t.regs 27 = G.g → t.regs 10 ≠ 0 →
      GoSpent G.H a.sp [(a.sp + word 8, 16)] fee G.start t.mem → Served G.p lib post t) :
    Served G.p lib post ⟨btcdRV64CheckScriptParsesBase, r, G.start⟩ := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have access : Parse.Readable G.p (a.sp - word 224) (r 27) (r 11) bytes := by
    rw [thread, arg]
    exact parseAccess f deep slots code.parser code.next tables code.barrier.1
      code.barrier.2.1 script
  have whole := (f.held.base f.held.read).1
  obtain ⟨s0, run0, first, capacity, started⟩ :=
    Parse.startLoop access code.parser.2.2 code.next.2.2
      (stack.trans (BitVec.sub_add_cancel _ (word 224)).symm) version len (by
        rw [thread, base 224 (by omega)]
        have := f.bound
        omega) code.barrier.2.2 (fun i hi => by rw [arg]; exact contents i hi) tables.live
  obtain ⟨⟨pc1, r1, m1⟩, run1, kept, cap1, i, hi, ready, failed⟩ :=
    Parse.reach_failure access size (by rw [more]; exact fits) (by rw [more]; exact small) 0 s0
      first capacity (by simpa using wrong)
  obtain rfl : pc1 = _ := ready.1
  have h := Parse.pushAccess access ready cap1 hi size (by rw [more]; exact fits)
    (by rw [more]; exact small)
  obtain ⟨_, link1, top1, thread1, tok1, _, _, _, saved1, _⟩ := ready
  dsimp only at link1 top1 thread1 tok1 saved1 kept
  have wide : a.sp.toNat + 24 ≤ 2 ^ 64 := by omega
  have writes1 : Changes (touched a.sp) G.start m1 :=
    (preserved_changes (by omega) wide started).trans (preserved_changes (by omega) wide kept)
  have writes := writes1.trans (spilled_changes top1 tok1)
  have fr1 := (touched_spent f deep (by omega) writes1).frame f (touched_spare f (by omega))
  have spent2 := touched_spent f deep (by omega) writes
  have fr2 := spent2.frame f (touched_spare f (by omega))
  have name (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
      DataAccess G.p.readable (record btcdRV64OpcodesBase bytes[i] + o) 8 :=
    Spend.rvSlot (code.table.read _) (record_lined code.table.lined) fits (by decide) even
  obtain ⟨why, reason, ⟨pc2, r2, m2⟩, run2, at2, mem2, args⟩ :=
    Next.checked_concat h failed (name 8 (by decide) (by decide)) (name 16 (by decide) (by decide))
      (code.jump.now fr1) code.jump.1
  dsimp only at at2 mem2 args
  subst at2 mem2
  refine .block (post := fun t => t = _) ⟨_, (run0.trans run1).trans run2, rfl⟩ fun _ eq => ?_
  subst eq
  have b2 : GoFrame G.p G.H ⟨a.sp - word 328, 0, 352⟩ G.g G.I G.start (Next.spilled r1 m1) :=
    fr2.callee (k := 328) (d := 0) (top := 352) (by omega) (by omega) rfl
  have link2 := h.saved
  have tok2 : readLE (Next.spilled r1 m1) (Next.frame (r1 2) + 112) 8 = r1 10 := by
    rw [Next.spilled]
    exact Btcd.RiscV.readLE_store64 _ _ _
  have at_ : Next.frame (r1 2) = a.sp - word 328 := by
    rw [top1, Next.frame, word, word]
    bv_omega
  rw [at_] at link2 tok2 args
  have goroutine : r1 27 = G.g := thread1.trans thread
  rw [goroutine] at args
  have room2 := spent2.grown.room
  refine failedCalls code b2 (by rw [base 328 deep]; omega) args pay (by omega)
    fun r5 m5 sp5 g5 spent5 => ?_
  have b5 := spent5.frame b2 (spares b2)
  have still (off : Nat) (fits : off + 8 ≤ 352) (gap : off + 8 ≤ 8 ∨ 104 ≤ off) :
      readLE m5 (a.sp - word 328 + word off) 8 =
        readLE (Next.spilled r1 m1) (a.sp - word 328 + word off) 8 :=
    spent5.read (b2.slot fits) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact b2.clear (off := off) (l := 8) (n := 96) (by omega) fits (show 8 + 96 ≤ 352 by decide)
  have link5 : readLE m5 (Next.frame (r1 2)) 8 = r1 1 := by
    rw [at_, ← link2, show a.sp - word 328 = a.sp - word 328 + word 0 from (BitVec.add_zero _).symm]
    exact still 0 (by decide) (by decide)
  have tok5 : readLE m5 (Next.frame (r1 2) + 112) 8 = r1 10 := by
    rw [at_, ← tok2]
    exact still 112 (by decide) (by decide)
  have off5 : readLE m5 btcdRV64Barrier 4 = 0 := (b5.read code.barrier.1).trans code.barrier.2.2
  have next5 := code.next.now b5
  have reload : DataAccess G.p.readable (Next.frame (r1 2) + 112) 8 := by
    rw [at_]
    exact b5.load (off := 112) (show 112 + 8 ≤ 352 by decide) (by decide)
  obtain ⟨before, ⟨pc6, r6, m6⟩, tail, dec, last, at6, ra6, sp6, g6, no6, mem6, err6⟩ :=
    Next.checked_publish_error r5 m5 why (r1 10) (r1 1) (r1 2) (by exact next5) h.entry.text
      h.entry.link reload h.write h.entry.aligned h.barrier h.text h.link.1.flip
      (sp5.trans at_.symm) link5 h.aligned tok5 h.flag off5
  dsimp only at at6 ra6 sp6 g6 no6 mem6 err6
  obtain rfl : pc6 = _ := at6.trans link1
  refine .block (post := fun t => t = _) ⟨_, tail.tail last, rfl⟩ fun _ eq => ?_
  subst eq
  have spent5' : GoSpent G.H a.sp [(a.sp + word 8, 16)] fee (Next.spilled r1 m1) m5 :=
    fr2.rise deep spent5 fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact .inl ⟨8, rfl, show 8 + 96 ≤ 328 by decide⟩
  have fr5 := spent5'.frame fr2 (touched_spare f (by omega))
  have place : r1 10 = a.sp - word 112 := by
    rw [tok1, word, word]
    bv_omega
  have framed := Tokenizer.setError_framed m5 (r1 10) btcdRV64ErrorITabBase (r5 10)
  rw [← mem6] at framed
  have spent6 : GoSpent G.H a.sp [(a.sp + word 8, 16)] 0 m5 m6 :=
    .below fr5 (k := 112) (n := 88) (.framed (by rwa [place] at framed) (.head _)) (by omega)
      (by decide)
  have fr6 := spent6.frame fr5 (touched_spare f (by omega))
  have link6 : readLE m6 (a.sp - word 224) 8 = link := by
    rw [← ret, ← saved1, ← spilled_link (m := m1) top1 tok1]
    refine (framed _ _ ?_).trans ?_
    · rw [tok1]
      simpa using (show DisjointRead (a.sp - word 224 + 112) 88 (a.sp - word 224 + 0) 8 from
        DisjointRead.atOffsets _ (by decide))
    · have same : a.sp - word 224 = a.sp - word 328 + word 104 := by
        rw [word, word, word]
        bv_omega
      rw [same]
      exact still 104 (by decide) (by decide)
  rw [tok1] at err6
  have parser6 := code.parser.now fr6
  obtain ⟨pre, t, run, dec7, last7, at7, sp7, g7, itab, _, mem7⟩ :=
    Parse.returnError (r := r6) (by exact parser6) access.layout (sp6.trans top1) no6 link6 even
      err6
  refine .block (post := fun t' => t' = t) ⟨_, run.tail last7, rfl⟩ fun _ eq => ?_
  subst eq
  refine k _ at7 (sp7.trans (BitVec.sub_add_cancel _ (word 224)))
    (g7.trans (g6.trans g5)) (by rw [itab]; decide +kernel) ?_
  rw [mem7]
  exact ((spent2.trans spent5').trans spent6).weaken (by omega)

end BtcLean.Impl.ISA.RV64.ScriptHash
