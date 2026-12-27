import BtcLean.Impl.ISA.LoopBody
import BtcLean.Impl.ISA.LoopCounted
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.RV64.GrowWords
import BtcLean.Impl.ISA.RV64.IfPop
import BtcLean.Impl.ISA.RV64.LoopPush
import BtcLean.Impl.ISA.RV64.OpIfCode

/-!
  # The new word of OP_IF and OP_NOTIF on RV64

  opcodeIf and opcodeNotIf append a word to the array of the open conditionals.
  When the array is full, growslice returns a longer one with a copy of the old
  words.

  Checked claim: after the stores the function returns nil, and the memory holds
  the state of the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.OpIf

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Body Ground Items ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop (BarrierOff)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- What the two functions need besides the contract of the loop. -/
structure Known (G : Ground) (lib : Library) (base : Word) (code : Array (BitVec 8)) : Prop where
  /-- The function. -/
  self : Linked G.p G.I G.start (base, code)
  /-- popIfBool. -/
  pop : IfCode G lib
  /-- The trampoline to growslice. -/
  jump : Linked G.p G.I G.start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline)
  /-- growslice. -/
  body : Linked G.p G.I G.start (btcdRV64GrowSliceBase, btcdRV64GrowSlice)
  /-- The type of the words. -/
  type : Constant G.p G.I G.start (btcdRV64IntTypeBase, btcdRV64IntType)
  /-- The write barrier is off. -/
  barrier : BarrierOff G.p G.I G.start
  /-- The library serves growslice for an array of words. -/
  grow : GrowsWords G.p lib G.H

variable {j : Job} {lib : Library} {v : Visit} {m mid : Memory} {r : Nat → Word}
  {base ra : Word} {code : Array (BitVec 8)} {neg c : Bool} {rest : List (List UInt8)}
  {items : List Item} {d cost : Nat}

/-- The linked trampoline jumps to growslice. -/
theorem grow_jump {p : Permissions}
    (code : Mapped btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline m)
    (ex : TextAccess p btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline.size) :
    CheckedArrives p ⟨btcdRV64GrowSliceTrampolineBase, r, m⟩ (fun t =>
      t.pc = btcdRV64GrowSliceBase ∧ (∀ i, i ≠ 31 → t.regs i = r i) ∧ t.mem = m) := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i _ => by simp [put, *], rfl⟩

/-- A slot of the frame is apart from an object of the routine. -/
theorem slot_clear {o : Word} {n off : Nat} {l : List (Nat × Word)} {rs : List (Word × Nat)}
    (h : Given j v m) (deep : 88 + d ≤ v.a.depth)
    (b : Body (ground j v m) (v.a.sp - word 88) d 88 40 rs m cost l mid)
    (own : GoOwned j.p j.H v.a v.I o n mid) (f : GoFrame j.p j.H v.a v.g v.I m mid)
    (fits : off + 8 ≤ 136) : DisjointRead o n (v.a.sp - word 88 + word off) 8 := by
  have top := h.area.2
  exact ((own.callee (k := 88) (d := d) (top := 136) f deep (by omega)).frame b.stage.frame
    fits).flip

/-- The slot behind the open conditionals lies in the array. -/
theorem last_access {allowed : Word → Prop} {conds : Word} {outer : List Bool} {room : Nat}
    (span : Span allowed conds (8 * room)) (line : conds.toNat % 8 = 0)
    (few : outer.length + 1 ≤ room) : DataAccess allowed (lastCond conds outer) 8 := by
  have wrap := span.1
  have at_ : (lastCond conds outer).toNat = conds.toNat + 8 * outer.length := by
    rw [lastCond, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨by omega, by omega, fun i lt => ?_⟩
  have := span.2 (8 * outer.length + i) (by omega)
  rwa [lastCond, word, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The function stores the new word in the array of the open conditionals and
returns nil. -/
theorem ends (h : Given j v m) (known : Known (ground j v m) lib base code)
    (blocks : Code base code neg) (deep : 88 + d ≤ v.a.depth)
    (b : Body (ground j v m) (v.a.sp - word 88) d 88 40 [(j.pl.vm + 296, 8)] m cost
      [(128, j.pl.vm), (0, ra)] mid)
    (stack : Items (ground j v m) items mid) (same : rest = items.map Item.bytes)
    (sp : r 2 = v.a.sp - word 88) (g : r 27 = v.g) (self : r 14 = j.pl.vm)
    (new : r 5 = condWord c v.st.conditions) (even : ra &&& ~~~1 = ra)
    (link : base + BitVec.ofNat 64 148 &&& ~~~1 = base + BitVec.ofNat 64 148)
    (cheap : cost ≤ j.H.charge 24) (error : j.H.charge 24 ≤ j.fee)
    (fee : PaysGrowth j.H j.ctx.script.length j.growth j.fee) :
    Served j.p lib (fun t => t.pc = ra ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions })
          (t.regs 10) t.mem)
      ⟨base + BitVec.ofNat 64 112, r, mid⟩ := by
  have least := cheap
  have cheap : cost ≤ j.fee := cheap.trans error
  have top := h.area.2
  have few : v.st.conditions.length ≤ j.ctx.script.length := by
    have := h.nested
    have := h.position.2
    have := h.next.2
    omega
  have script := h.holds.engine.size.2.2
  have up : v.a.sp - word 88 + 88 = v.a.sp := BitVec.sub_add_cancel _ _
  have engine := h.holds.engine
  have at_ := h.popped ((b.changed cheap).wider (by simp) le_rfl) le_rfl ⟨items, same, stack⟩
  obtain ⟨line, fits, small, words⟩ := at_.conditions
  obtain ⟨base_, len, size⟩ := at_.record
  dsimp only at base_ len size fits words
  have fr := b.stage.frame
  have full : GoFrame j.p j.H v.a v.g v.I m mid :=
    (b.changed cheap).frame h.frame fun x mem r one =>
      h.holds.spare h.frame top.ge x mem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at one
        rcases one with rfl | rfl <;> simp [cells, openWords])
  have own3 : GoOwned j.p j.H v.a v.I (j.pl.vm + 352) 24 mid :=
    at_.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])
  have own7 : GoOwned j.p j.H v.a v.I v.conds (8 * v.room) mid :=
    at_.owned (v.conds, 8 * v.room) (by simp [cells])
  have zero : v.a.sp - word 88 + word 0 = v.a.sp - word 88 := BitVec.add_zero _
  have load : DataAccess j.p.readable (v.a.sp - word 88) 8 := by
    have := fr.load (off := 0) (by dsimp only; omega) rfl
    rwa [show (v.a.sp - word 88 + word 0) = v.a.sp - word 88 from zero] at this
  have back := b.words.get (off := 0) rfl
  rw [zero] at back
  by_cases room : v.st.conditions.length + 1 ≤ v.room
  · have access : DataAccess j.p.writable (lastCond v.conds v.st.conditions) 8 :=
      last_access own7.write line room
    refine .block (blocks.stores _ ra _ _ _ _ _ _ _ _ (known.self.now fr) known.self.1
      ⟨sp, self, new, engine.read, engine.write, engine.lined.1, room, small, len, base_, size,
        access, load, ?_⟩) fun t ⟨pc, sp1, g1, nil, mem⟩ =>
          .done ⟨pc.trans even, sp1.trans up, g1.trans g, ?_⟩
    · refine (Changes.read (rs := [(v.conds, 8 * v.room)]) (.store (off := 8 *
        v.st.conditions.length) (.head _) (by omega) rfl _ _) ?_).trans
          ((Changes.read (rs := [(j.pl.vm + 352, 24)]) (.store (off := 8) (.head _) (by decide)
            (BitVec.add_assoc _ _ _).symm _ _) ?_).trans back)
      · have := slot_clear h deep b own7 full (off := 0) (by decide)
        rw [zero] at this
        exact fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact this
      · have := slot_clear h deep b own3 full (off := 0) (by decide)
        rw [zero] at this
        exact fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact this
    · rw [nil, mem]
      exact h.extend ((b.changed cheap).wider (by simp) le_rfl) le_rfl ⟨items, same, stack⟩ room
  have all : v.room = v.st.conditions.length := by omega
  rw [all] at size own7
  refine .block (blocks.grows _ _ _ _ v.st.conditions.length _ _ _ (known.self.now fr)
    known.self.1 ⟨sp, self, new, engine.read, engine.lined.1, by omega, len, base_, size, b.low.2.1,
      b.low.2.2⟩) fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, old1, more1, full1, one1, type1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 old1 more1 full1 one1 type1 mem1
  subst pc1
  have b1 := b.puts (st := [(80, 8, condWord c v.st.conditions)])
    (q := [(80, condWord c v.st.conditions), (128, j.pl.vm), (0, ra)]) (by decide) rfl rfl
  have stack1 : Items (ground j v m) items m1 := by
    rw [mem1]
    exact b.puts_items (by decide) rfl stack
  rw [← mem1] at b1
  refine .block (grow_jump (r := r1) (known.jump.now b1.stage.frame) known.jump.1)
    fun ⟨_, r2, m2⟩ ⟨pc2, regs2, mem2⟩ => ?_
  dsimp only at pc2 regs2 mem2
  subst pc2 mem2
  have full1' : GoFrame j.p j.H v.a v.g v.I m m2 :=
    (b1.changed cheap).frame h.frame fun x mem r one =>
      h.holds.spare h.frame top.ge x mem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at one
        rcases one with rfl | rfl <;> simp [cells, openWords])
  have own7' : GoOwned j.p j.H v.a v.I v.conds (8 * v.st.conditions.length) m2 := by
    have := (h.holds.owned (v.conds, 8 * v.room) (by simp [cells])).after b1.spent.grown
    rwa [all] at this
  have fr1 := b1.stage.frame
  have low7 := own7'.callee (k := 88) (d := d) (top := 136) full1' deep (by omega)
  have sp2 : r2 2 = v.a.sp - word 88 := (regs2 2 (by decide)).trans sp1
  have room1 : j.fee + j.hoard v.st.validationWeight v.room ≤ j.H.room m2 + cost :=
    le_trans h.rich b1.spent.grown.room
  have call : WordsCall j.p j.H v.st.conditions.length ⟨btcdRV64GrowSliceBase, r2, m2⟩ := by
    refine ⟨rfl, known.body.now fr1, ?_, ⟨(regs2 11 (by decide)).trans more1,
      (regs2 12 (by decide)).trans full1, (regs2 13 (by decide)).trans one1, by omega⟩,
      ⟨(regs2 14 (by decide)).trans type1, known.type.now fr1, known.type.1⟩, ?_, ?_, ?_⟩
    · dsimp only
      rw [regs2 1 (by decide), link1]
      exact link
    · dsimp only
      rw [regs2 10 (by decide), old1, sp2]
      exact ⟨low7.safe, own7'.read⟩
    · dsimp only
      rw [sp2]
      exact ⟨fr1.held.high fr1.held.write (by dsimp only; omega),
        fr1.held.high fr1.held.read (by dsimp only; omega)⟩
    · dsimp only
      rw [regs2 10 (by decide), old1, sp2]
      exact low7.frame fr1 (off := 8) (l := 40) (by change 8 + 40 ≤ 136; omega)
  refine known.grow.enter call (fun k more wide le => ?_) fun ⟨_, r3, m3⟩ reply => ?_
  · have := fee _ k few more wide le
    have := j.hoard_grow (weight := v.st.validationWeight) (n := v.room) (k := k) (by omega)
      (by omega)
    rw [all] at this room1
    dsimp only
    change j.H.charge (8 * k) ≤ j.H.room m2
    omega
  obtain ⟨pc3, sp3, g3, more3, ⟨cap, cap3, new3⟩, kept3⟩ := reply
  dsimp only at pc3 sp3 g3 more3 cap3 new3 kept3
  rw [regs2 1 (by decide), link1] at pc3
  rw [sp2] at sp3 kept3
  rw [regs2 27 (by decide), g1, g] at g3
  rw [regs2 10 (by decide), old1] at new3
  subst pc3
  have spent3 : GoSpent j.H (v.a.sp - word 88) [(v.a.sp - word 88 + word 8, 40)]
      (j.H.charge (8 * cap)) m2 m3 :=
    ⟨new3.grown, fun x safe off => kept3 x safe (off _ (.head _))⟩
  have pay := fee _ cap few new3.size.1 new3.wide new3.size.2
  have b2 := b1.step (o := 8) (n := 40) (spent3.wider (by simp) le_rfl) rfl (by decide)
    (by decide)
  have stack2 : Items (ground j v m) items m3 :=
    b1.stage.same stack1 spent3 (by dsimp only; omega)
  have fr2 := b2.stage.frame
  have own : GoOwned j.p j.H v.a v.I (r3 10) (8 * cap) m3 :=
    .fresh full1' new3.read new3.write new3.free new3.live
  have pay' : cost + j.H.charge (8 * cap) ≤ j.fee + j.growth * (cap - v.room) := by
    rw [all]
    omega
  have full3 : GoFrame j.p j.H v.a v.g v.I m m3 :=
    b2.outside.frame h.frame fun x mem r one =>
      h.holds.spare h.frame top.ge x mem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at one
        rcases one with rfl | rfl <;> simp [cells, openWords])
  have own3' : GoOwned j.p j.H v.a v.I (j.pl.vm + 352) 24 m3 :=
    (h.holds.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])).after b2.spent.grown
  have gap3 {off : Nat} (fits : off + 8 ≤ 136) :
      Clear [(j.pl.vm + 352, 24)] (v.a.sp - word 88 + word off) 8 := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact slot_clear h deep b2 own3' full3 fits
  have gap7 {off : Nat} (fits : off + 8 ≤ 136) :
      Clear [(r3 10, 8 * cap)] (v.a.sp - word 88 + word off) 8 := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact slot_clear h deep b2 own full3 fits
  have store (x : Memory) (off : Nat) (fits : off + 8 ≤ 24) (a w : Word)
      (at_ : a = j.pl.vm + 352 + word off) :
      Changes [(j.pl.vm + 352, 24)] x (storeLE 8 x a w) := .store (.head _) fits at_ _ _
  have capped := store m3 16 (by decide) (j.pl.vm + 368) (word cap)
    (BitVec.add_assoc j.pl.vm 352 (word 16)).symm
  have moved : Changes [(j.pl.vm + 352, 24)] m3 (renewed m3 j.pl.vm (r3 10) (word cap)) :=
    capped.trans (store _ 0 (by decide) (j.pl.vm + 352) (r3 10) (BitVec.add_zero _).symm)
  have flag : readLE m3 btcdRV64Barrier 4 = 0 :=
    (fr2.read known.barrier.2.1).trans known.barrier.2.2
  have back2 := b2.words.get (off := 0) rfl
  have copied : ∀ i < 8 * v.st.conditions.length, m3 (r3 10 + word i) = m (v.conds + word i) := by
    intro i lt
    refine (new3.copied i lt).trans ?_
    refine (h.holds.others h.frame top.ge (b1.changed cheap) [1, 5] (i := 7)
      (q := (v.conds, 8 * v.room)) (fun r mem => ⟨1, by simp, ?_⟩) rfl (by decide)).1 _
        (hits_offset (by omega))
    obtain rfl := List.mem_singleton.mp mem
    rfl
  refine .block (blocks.renews _ ra _ _ _ (condWord c v.st.conditions) v.st.conditions _ _ _
    (known.self.now fr2) known.self.1 ⟨sp3, rfl, more3, cap3, b2.low.1, b2.low.2.2,
      b2.words.get (off := 128) rfl, engine.write, engine.lined.1, known.barrier.1, ?_, ?_,
      last_access new3.write new3.lined new3.size.1, ?_⟩) fun t ⟨pc, sp4, g4, nil, mem⟩ =>
          .done ⟨pc.trans even, sp4.trans up, g4.trans g3, ?_⟩
  · exact (capped.read (.single fun i lt => own3'.apart _ (known.barrier.2.1.2 i lt))).trans flag
  · exact (moved.read (gap3 (off := 80) (by decide))).trans (b2.words.get (off := 80) rfl)
  · rw [← zero]
    refine (Changes.read (rs := [(r3 10, 8 * cap)]) (.store (off := 8 * v.st.conditions.length)
      (.head _) (by have := new3.size.1; omega) rfl _ _) (gap7 (by decide))).trans ?_
    exact ((moved.trans (store _ 8 (by decide) _ _
      (BitVec.add_assoc j.pl.vm 352 (word 8)).symm)).read (gap3 (by decide))).trans back2
  · rw [nil, mem]
    exact h.regrow (b2.outside.wider (by simp) le_rfl) pay'
      (by have := new3.size; omega) ⟨items, same, stack2⟩ own
      (fun i lt live => new3.free i lt (b1.spent.grown.live _ live)) copied new3.lined new3.size.1
      (by have := new3.size.2; omega)

end BtcLean.Impl.ISA.RV64.OpIf
