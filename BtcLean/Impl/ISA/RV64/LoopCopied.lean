import BtcLean.Impl.ISA.RV64.LoopSave

/-!
  # Step copies the stack after the first script of a P2SH input on RV64

  Checked claims:
  * From the return of DropN, Step calls getStack and stores the new slice in
    the engine. The copy holds the items of the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.SavedStack (New getStack_run)
open BtcLean.Impl.ISA.RV64.ScriptHash (saveCall saveReturn saving saveSlice frameKept)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- Step copied the main stack. It is at the place where all cases meet. -/
structure Copied (j : Job) (w : Turn) (back link q : Word) (items : List Item) (m : Memory)
    (t : State) : Prop where
  /-- The place where all cases meet. -/
  pc : t.pc = btcdRV64EngineStepBase + word 814
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp - word 256
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The engine. -/
  self : t.regs 5 = j.pl.vm
  /-- The frame of Step. -/
  keeps : Keeps back j.pl.vm w.a.sp t.mem
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge (24 * items.length)) m t.mem
  /-- The index of the next script. -/
  index : readLE t.mem (j.pl.vm + 152) 8 = 1
  /-- The altstack is empty, and no opcode is counted. -/
  zeros : readLE t.mem (j.pl.vm + 328) 8 = 0 ∧ readLE t.mem (j.pl.vm + 376) 8 = 0
  /-- The bytes of the copy are new. -/
  fresh : ∀ x, Hits (q, 24 * items.length) x → j.H.live t.mem x ∧ ¬j.H.live m x
  /-- The copy. -/
  saved : Saved j.p (fun x => w.I x ∨ Hits (q, 24 * items.length) x) t.mem j.pl.vm q items

variable {j : Job} {lib : Library} {w : Turn} {m m2 heap : Memory} {r r2 : Nat → Word}
  {link back : Word}

/-- getStack copies the main stack. -/
theorem copy_makes {cost : Nat} (h : Ready (j.under 256) w m) (need : 40 ≤ j.need)
    (code : StepCode j.p w.I m) (save : SaveCode j.p lib j.H w.I m)
    (total2 : GoSpent j.H w.a.sp (advanceWords j.pl) cost m m2)
    (room : j.H.charge (24 * w.st.stack.length) ≤ j.H.room m2)
    (h2 : Frames j.p j.H w.a w.g w.I j.pl.vm m2)
    (link2 : r2 1 = btcdRV64EngineStepBase + 332) (sp2 : r2 2 = w.a.sp - word 256)
    (g2 : r2 27 = w.g) (arg2 : r2 10 = j.pl.vm + 288) (keeps2 : Keeps back j.pl.vm w.a.sp m2)
    (hold2 : Holding link j.pl.vm w.a.sp m2) :
    Served j.p lib (fun t => ∃ items, w.st.stack = items.map Item.bytes ∧
      Stacked j.p w.I m2 (j.pl.vm + 296) j.pl.main j.pl.rows items ∧ items.length ≤ 1000 ∧
      t.pc = btcdRV64EngineStepBase + 332 ∧ t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧
      t.regs 11 = word items.length ∧ t.regs 12 = word items.length ∧
      New j.p j.H (w.a.callee 256 (w.a.depth - 256) 16) j.pl.main items.length m2 t.mem
        (t.regs 10) ∧
      Frames j.p j.H w.a w.g w.I j.pl.vm t.mem ∧ Keeps back j.pl.vm w.a.sp t.mem ∧
      Holding link j.pl.vm w.a.sp t.mem ∧
      GoSpent j.H w.a.sp [] (j.H.charge (24 * items.length)) m2 t.mem)
      ⟨btcdRV64GetStackBase, r2, m2⟩ := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨⟨items, eq, held⟩, _⟩ := h.advance_kept total2
  have few : items.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.small
    rw [eq, List.length_map] at this
    omega
  have size : w.st.stack.length = items.length := by rw [eq, List.length_map]
  have wide := e.wide.1
  rw [size] at room
  have same2 : ∀ x, w.I x → m2 x = m x := (h.stretch (turn_spent (advance_turn total2))).1
  have grown2 := total2.grown
  have own296 : GoOwned j.p j.H w.a w.I (j.pl.vm + 296) 8 m2 :=
    (h.holds.owned _ (List.mem_of_getElem? (i := 1) rfl)).after grown2
  have ownMain : GoOwned j.p j.H w.a w.I j.pl.main (24 * j.pl.rows) m2 :=
    (h.holds.owned _ (List.mem_of_getElem? (i := 5) rfl)).after grown2
  -- For getStack the main stack is an input.
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  let I' : Word → Prop := fun x => (w.I x ∨ Hits (j.pl.vm + 296, 8) x) ∨
    Hits (j.pl.main, 24 * j.pl.rows) x
  have view : GoFrame j.p j.H w.a w.g I' m2 m2 :=
    (h2.frame.protect (J := Hits (j.pl.vm + 296, 8)) (fun x hit => by
        obtain ⟨o, lt, rfl⟩ := hit.offset
        exact own296.off.2 o lt) fun x hit => by
        obtain ⟨o, lt, rfl⟩ := hit.offset
        exact own296.safe.2 o lt).protect (J := Hits (j.pl.main, 24 * j.pl.rows)) (fun x hit => by
        obtain ⟨o, lt, rfl⟩ := hit.offset
        exact ownMain.off.2 o lt) fun x hit => by
        obtain ⟨o, lt, rfl⟩ := hit.offset
        exact ownMain.safe.2 o lt
  have low := view.callee (k := 256) (d := w.a.depth - 256) (top := 16) (by omega) (by omega) rfl
  have up {b : Word} {n : Nat} (span : Span w.I b n) : Span I' b n :=
    span.mono fun _ mem => .inl (.inl mem)
  have linked {t : Word × Array (BitVec 8)} (l : Linked j.p w.I m t) : Linked j.p I' m2 t :=
    ⟨l.1, up l.2.1, fun i lt => (same2 _ (l.2.1.2 i lt)).trans (l.2.2 i lt)⟩
  have keep {b : Word} {n : Nat} (span : Span w.I b n) : readLE m2 b n = readLE m b n :=
    Taproot.read_kept same2 span
  have record : Span I' (j.pl.vm + 288) 24 := by
    have one := e.fixed (j.pl.vm + 288, 8) (by simp [fixedWords])
    have two := e.fixed (j.pl.vm + 304, 24) (by simp [fixedWords])
    refine ⟨(e.read.field 288 24 (by decide)).1, fun i lt => ?_⟩
    have : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 := by omega
    rcases this with a | a | a
    · exact .inl (.inl (one.2 i a))
    · refine .inl (.inr ?_)
      have := hits_offset (a := j.pl.vm + 296) (n := 8) (i := i - 8) (by omega)
      rwa [show j.pl.vm + 296 + word (i - 8) = j.pl.vm + 288 + BitVec.ofNat 64 i by
        rw [word]; bv_omega] at this
    · refine .inl (.inl ?_)
      have := two.2 (i - 16) (by omega)
      rwa [show j.pl.vm + 304 + BitVec.ofNat 64 (i - 16) = j.pl.vm + 288 + BitVec.ofNat 64 i by
        bv_omega] at this
  have main : Span I' j.pl.main (24 * items.length) := by
    have fits := ownMain.off.1
    exact ⟨by omega, fun i lt => .inr (hits_offset (by omega))⟩
  have lined288 : (j.pl.vm + 288).toNat % 8 = 0 := by
    have := e.read.1
    have := e.lined.1
    rw [BitVec.toNat_add, show (288 : Word).toNat = 288 from rfl]
    omega
  refine getStack_run save.alloc low (by change 40 ≤ w.a.depth - 256; omega) le_rfl
    (linked save.get) (linked save.jump) (linked save.body)
    ⟨save.desc.1, up save.desc.2.1, fun i lt =>
      (same2 _ (save.desc.2.1.2 i lt)).trans (save.desc.2.2 i lt)⟩
    ⟨up code.barrier.2.1, code.barrier.1, (keep code.barrier.2.1).trans code.barrier.2.2⟩
    ⟨record, e.read.field 288 24 (by decide), lined288⟩
    ⟨(keep (e.fixed (j.pl.vm + 288, 8) (by simp [fixedWords]))).trans e.main.1, by
      rw [BitVec.add_assoc]; exact held.1⟩ (by omega)
    ⟨main, ⟨main.1, fun i lt => ownMain.read.2 i (by omega)⟩, e.lined.2.1⟩ sp2 g2
    arg2 (by rw [link2]; decide) room fun ⟨_, r3, m3⟩ got => ?_
  obtain ⟨pc3, sp3, g3, count3, copy⟩ := got
  dsimp only at pc3 sp3 g3 count3 copy
  rw [link2] at pc3
  subst pc3
  -- What getStack changed.
  have spent3 : GoSpent j.H w.a.sp [] (j.H.charge (24 * items.length)) m2 m3 :=
    step_spent h2.frame h2.area.1 (by decide) copy.step
  have h3 := h2.after spent3 fun _ _ => nofun
  obtain ⟨keeps3, hold3⟩ := h2.called (by decide) copy.step copy.link keeps2 hold2
  exact .done ⟨items, eq, held, few, rfl, sp3, g3, count3.1, count3.2, copy, h3, keeps3, hold3,
    spent3⟩

/-- Step stores the slice of the copy in the engine. -/
theorem copy_stores {q : Word} {n : Nat} (h3 : Frames j.p j.H w.a w.g w.I j.pl.vm heap)
    (own264 : GoOwned j.p j.H w.a w.I (j.pl.vm + 264) 24 heap) (sp3 : r 2 = w.a.sp - word 256)
    (g3 : r 27 = w.g) (slice : r 10 = q ∧ r 11 = word n ∧ r 12 = word n)
    (keeps3 : Keeps back j.pl.vm w.a.sp heap) (hold3 : Holding link j.pl.vm w.a.sp heap) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + 332, r, heap⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + 814 ∧ t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧
        t.regs 5 = j.pl.vm ∧ Changes [(j.pl.vm + 264, 24)] heap t.mem ∧
        GoSpent j.H w.a.sp [(j.pl.vm + 264, 24)] 0 heap t.mem ∧
        Keeps back j.pl.vm w.a.sp t.mem ∧ Holding link j.pl.vm w.a.sp t.mem ∧
        readLE t.mem (j.pl.vm + 264) 8 = q ∧ readLE t.mem (j.pl.vm + 272) 8 = word n ∧
        readLE t.mem (j.pl.vm + 280) 8 = word n := by
  obtain ⟨read3, write3, align3⟩ := h3.spans
  refine Stepping.arrives (saveReturn (n := word n) (cap := word n) (q := q)
    h3.step.2.2 h3.step.1 (codeAway h3.engine.2.1 h3.step.1.2) read3 align3 h3.engine.2.1
    h3.engine.2.2 h3.barrier.1 h3.barrier.2.2 (fun i lt => own264.apart _ (h3.barrier.2.1.2 i lt))
    sp3 keeps3.2.2 slice) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4
  have writes4 : Changes [(j.pl.vm + 264, 24)] heap m4 := by
    rw [mem4]
    refine .trans (.trans (.store (off := 8) (.head _) (by decide) ?_ _ _)
      (.store (off := 16) (.head _) (by decide) ?_ _ _))
      (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
    · rw [BitVec.add_assoc]; rfl
    · rw [BitVec.add_assoc]; rfl
  obtain ⟨keeps4, hold4⟩ := h3.words (writes4.mono fun q mem => .tail _ mem) (fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨264, rfl, show 264 + 24 ≤ 440 by decide⟩) keeps3 hold3
  refine ⟨_, .refl, rfl, sp4, g4.trans g3, self4, writes4,
    .store own264 (.head _) writes4, keeps4, hold4, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [mem4] <;>
    simp (disch := decide) only [saveSlice, DisjointRead.read_field, Scan.read_eight]

/-- From the return of DropN to the place where all cases meet. -/
theorem copies (h : Ready (j.under 256) w m) (need : 40 ≤ j.need) (top : 40 ≤ w.a.top)
    (code : StepCode j.p w.I m) (save : SaveCode j.p lib j.H w.I m) (first : j.pl.index = 0)
    (marked : readLE m (j.pl.vm + 82) 1 = 1)
    (room : j.H.charge (24 * w.st.stack.length) ≤ j.H.room heap)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (keeps : Keeps back j.pl.vm w.a.sp heap)
    (hold : Holding link j.pl.vm w.a.sp heap) :
    Served j.p lib (fun t => ∃ q items, w.st.stack = items.map Item.bytes ∧
      Copied j w back link q items heap t)
      ⟨btcdRV64EngineStepBase + word 292, r, heap⟩ := by
  refine Served.block (copy_asks h top code first marked spent none stack thread keeps hold)
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, arg2, h2, keeps2, hold2, spent2, i2, a2, c2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 arg2 h2 keeps2 hold2 spent2 i2 a2 c2
  subst pc2
  have sub : ∀ q ∈ altWords j.pl, q ∈ advanceWords j.pl := fun q mem => by
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have total2 := (spent.wider sub le_rfl).trans spent2
  refine (copy_makes h need code save total2 (by have := spent2.grown.room; omega) h2 link2 sp2 g2
    arg2 keeps2 hold2).bind fun ⟨_, r3, m3⟩ ⟨items, eq, held, few, pc3, sp3, g3, count3, cap3, copy,
      h3, keeps3, hold3, spent3⟩ => ?_
  dsimp only at pc3 sp3 g3 count3 cap3 copy h3 keeps3 hold3 spent3
  subst pc3
  have own (q : Word × Nat) (mem : q ∈ advanceWords j.pl) : GoOwned j.p j.H w.a w.I q.1 q.2 m2 :=
    (h.advance_own q mem).after total2.grown
  have own264 : GoOwned j.p j.H w.a w.I (j.pl.vm + 264) 24 m2 := by
    have := owned_part (own (j.pl.vm + 176, 112) (by simp [advanceWords]))
      (off := 88) (k := 24) (show 88 + 24 ≤ 112 by decide)
    rwa [BitVec.add_assoc] at this
  refine Served.block (copy_stores (q := r3 10) (n := items.length) h3 (own264.after spent3.grown)
    sp3 g3 ⟨rfl, count3, cap3⟩ keeps3 hold3) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, writes4, spent4,
      keeps4, hold4, at1, at2, at3⟩ => .done ⟨r3 10, items, eq, ?_⟩
  dsimp only at pc4 sp4 g4 self4 writes4 spent4 keeps4 hold4 at1 at2 at3
  subst pc4
  generalize r3 10 = q at *
  have total : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge (24 * items.length)) heap m4 := by
    have := (spent2.trans (spent3.wider nofun le_rfl)).trans
      (spent4.mono (qs := advanceWords j.pl) fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨(j.pl.vm + 176, 112), by simp [advanceWords], 88, by rw [BitVec.add_assoc]; rfl,
          show 88 + 24 ≤ 112 by decide⟩)
    simpa using this
  have fits := copy.read.1.1
  -- The new array is apart from the old objects.
  have array : ∀ x, Hits (q, 24 * items.length) x → m4 x = m3 x := fun x hit => by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    refine writes4 _ fun r one => ?_
    obtain rfl := List.mem_singleton.mp one
    by_contra! inside
    have live := (own264.safe.2 _ inside).live
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at live
    exact copy.fresh o lt live
  have field (off : Nat) (old : GoOwned j.p j.H w.a w.I (j.pl.vm + word off) 8 m2)
      (inner : off + 8 ≤ 440) (away : off + 8 ≤ 264 ∨ 288 ≤ off) :
      readLE m4 (j.pl.vm + word off) 8 = readLE m2 (j.pl.vm + word off) 8 := by
    refine (writes4.read (.single (fields_apart j.pl.vm (i := off) (n := 8) (j := 264) (k := 24)
      (by omega) (by omega)))).trans ?_
    exact spent3.read old.safe fun _ => nofun
  have same : ∀ x, w.I x → m4 x = m2 x := fun x mem => (writes4 x fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact own264.apart x mem).trans
    (spent3.kept x (h2.frame.safe x mem) fun _ => nofun)
  refine ⟨rfl, sp4, g4, self4, keeps4, hold4, total,
    (field 152 (h.index_own.1.after total2.grown) (by decide) (by decide)).trans i2,
    ⟨(field 328 (own (j.pl.vm + 328, 8) (by simp [advanceWords])) (by decide) (by decide)).trans a2,
      (field 376 (own (j.pl.vm + 376, 8) (by simp [advanceWords])) (by decide) (by decide)).trans
        c2⟩, fun x hit => ?_, ?_⟩
  · obtain ⟨o, lt, rfl⟩ := hit.offset
    exact ⟨spent4.grown.live _ (copy.live o lt), fun live => copy.fresh o lt
      (spent2.grown.live _ live)⟩
  refine ⟨at1, at3, ⟨at2, few, held.2.2.1.copied fun k lt x mem => ?_, fun x mem =>
    item_kept (held.2.2.2 x mem) fun y one => ⟨.inl one, same y one⟩⟩,
    ⟨fits, fun i lt => ⟨copy.read.1.2 i lt, .inr (hits_offset lt)⟩⟩, copy.read.2⟩
  refine Eq.trans ?_ (copy.copied k lt x mem)
  obtain ⟨o, rfl, le⟩ : ∃ o, x = word o ∧ o + 8 ≤ 24 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨0, rfl, by decide⟩
    · exact ⟨8, rfl, by decide⟩
    · exact ⟨16, rfl, by decide⟩
  have := read_part array fits (off := 24 * k + o) (k := 8) (by omega)
  rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this

end BtcLean.Impl.ISA.RV64.Loop
