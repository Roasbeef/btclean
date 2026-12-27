import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.OpIfCode
import BtcLean.Impl.ISA.X86.StackCall
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # The new word of OP_IF and OP_NOTIF on x86-64

  opcodeIf and opcodeNotIf append a word to the array of the open conditionals.
  When the array is full, growslice returns a longer one with a copy of the old
  words.

  Checked claim: after the stores the function returns nil, and the memory holds
  the state of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.OpIf

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- What the two functions need besides the contract of the loop. The allocator
gets `d` bytes of the stack. -/
structure Known (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) (base : Word) (code : Array (BitVec 8)) : Prop where
  /-- The function. -/
  self : Linked p I start (base, code)
  /-- popIfBool. -/
  pop : Linked p I start (btcdAMD64PopIfBoolBase, btcdAMD64PopIfBool)
  /-- PopBool. -/
  bool : Linked p I start (btcdAMD64PopBoolBase, btcdAMD64PopBool)
  /-- The code and the runtime calls for the removal of an item. -/
  needs : StackNeeds p lib H d I start
  /-- growslice. -/
  body : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice)
  /-- The type of the words. -/
  type : Constant p I start (btcdAMD64IntTypeBase, btcdAMD64IntType)
  /-- The write barrier is off. -/
  quiet : Quiet p I start
  /-- The library serves growslice for an array of words. -/
  grows : GrowsWords p lib H d

variable {j : Job} {lib : Library} {v : Visit} {m mid : Memory} {t : State}
  {base link : Word} {code : Array (BitVec 8)} {neg c : Bool} {rest : List (List UInt8)}
  {items : List Item} {d cost join next : Nat} {rs : List (Word × Nat)} {l : Segwit.Fields}

/-- The changes of the function up to some point, as the loop sees them. -/
theorem spent_so_far (h : Given j v m) (deep : 80 ≤ v.a.depth)
    (e : GoEffect j.p writerAssert j.H (v.a.sp - word 80)
      (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++ layout.area (v.a.sp - word 80)) cost m mid) :
    GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] cost m mid :=
      by
  refine (h.frame.lift (k := 80) deep e fun r mem => ?_).spent
  have up : v.a.sp - word 80 + word 88 = v.a.sp + word 8 := by
    rw [show word 88 = word 80 + word 8 by decide, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  simp only [ranges, Layout.area, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .inr ⟨(j.pl.vm + 296, 8), by simp, by rw [BitVec.add_assoc]; exact .refl _⟩
  · exact .inr ⟨(j.pl.main, 24 * j.pl.rows), by simp, .refl _⟩
  · exact .inl (.refl _)
  · exact .inr ⟨slots v.a.sp, by simp, by
      rw [show layout.frame + 8 = 88 from rfl, up]
      exact .refl _⟩

/-- A slot of the frame is apart from an object of the loop. -/
theorem slot_clear {o : Word} {n off : Nat} {start : Memory} (h : Given j v m)
    (deep : 80 + d ≤ v.a.depth) (f : GoFrame j.p j.H v.a v.g v.I m mid)
    (f' : GoFrame j.p j.H ⟨v.a.sp - word 80, d, 128⟩ v.g v.I start mid)
    (own : GoOwned j.p j.H v.a v.I o n mid) (fits : off + 8 ≤ 128) :
    DisjointRead o n (v.a.sp - word 80 + word off) 8 := by
  have top := h.area.2
  exact ((own.callee (k := 80) (d := d) (top := 128) f deep (by omega)).frame f' fits).flip

/-- The function stores the new word in the array of the open conditionals and
returns nil. -/
theorem ends (h : Given j v m) (known : Known j.p lib j.H d v.I m base code)
    (blocks : Blocks base code neg join next) {depth : Nat} (deep : 80 + depth ≤ v.a.depth)
    (low : 8 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (b : StackStage j.p j.H layout (ranges (j.pl.vm + 288) j.pl.main j.pl.rows) (v.a.sp - word 80)
      v.g depth v.I m m (j.pl.vm + 288) j.pl.main j.pl.rows [(120, 8, j.pl.vm), (80, 8, link)] cost
        items t.mem)
    (same : rest = items.map Item.bytes) (seen : ∀ x ∈ items, x.At j.p v.I m)
    (run : Runs (base + word join) (v.a.sp - word 80) v.g t)
    (self : t.regs 6 = j.pl.vm) (new : t.regs 2 = condWord c v.st.conditions)
    (cheap : cost ≤ j.H.charge 24) (error : j.H.charge 24 ≤ j.fee)
    (fee : PaysGrowth j.H j.ctx.script.length j.growth j.fee) :
    Served j.p lib (fun u => Runs link (v.a.sp + 8) v.g u ∧ u.regs 0 = 0 ∧
        After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions }) 0 u.mem)
        t := by
  have user := known.needs.slices.user
  have least := cheap
  have cheap : cost ≤ j.fee := cheap.trans error
  have top := h.area.2
  have few : v.st.conditions.length ≤ j.ctx.script.length := by
    have := h.nested
    have := h.position.2
    have := h.next.2
    omega
  have engine := h.holds.engine
  have script := engine.size.2.2
  have up : v.a.sp - word 80 + word 88 = v.a.sp + 8 := by
    rw [show word 88 = word 80 + 8 by decide, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have spent := spent_so_far h (by omega) b.stage.effect
  have wide {cost : Nat} {heap : Memory} (spent : GoSpent j.H v.a.sp
      [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] cost m heap) :
      GoFrame j.p j.H v.a v.g v.I m heap := spent.frame h.frame fun x mem r one =>
    h.holds.spare h.frame top.ge x mem r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl <;> simp [cells, openWords])
  have stacked {heap : Memory} (f : GoFrame j.p j.H v.a v.g v.I m heap)
      (holds : ScriptStack.Holds heap (j.pl.vm + 288) j.pl.main j.pl.rows items) :
      ∃ items, rest = items.map Item.bytes ∧
        Stacked j.p v.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items :=
    ⟨items, same, holds.stacked (by rw [BitVec.add_assoc]; rfl) fun y mem =>
      item_kept (seen y mem) fun x mine => ⟨mine, f.same x mine⟩⟩
  have stack := stacked (wide spent) b.holds
  have at_ := h.popped spent cheap stack
  obtain ⟨line, fits, small, words⟩ := at_.conditions
  obtain ⟨base_, len, size⟩ := at_.record
  dsimp only at base_ len size fits words
  have own3 : GoOwned j.p j.H v.a v.I (j.pl.vm + 352) 24 t.mem :=
    at_.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])
  have own7 : GoOwned j.p j.H v.a v.I v.conds (8 * v.room) t.mem :=
    at_.owned (v.conds, 8 * v.room) (by simp [cells])
  have link' : readLE t.mem (v.a.sp - word 80 + word 80) 8 = link :=
    b.stage.kept.holds (80, 8, link) (by simp)
  by_cases room : v.st.conditions.length + 1 ≤ v.room
  · have clear3 := slot_clear (off := 80) h deep (wide spent) b.stage.kept.frame own3 (by decide)
    have clear7 := slot_clear (off := 80) h deep (wide spent) b.stage.kept.frame own7 (by decide)
    refine Served.block (blocks.stores known.self user canonical b.stage.kept run self new
      engine.read engine.write base_ len size room small
      (own7.write.field (8 * v.st.conditions.length) 8 (by omega)) ?_)
      fun u ⟨run1, nil, mem⟩ => .done ⟨by rwa [up] at run1, nil, ?_⟩
    · refine (Changes.read (rs := [(v.conds, 8 * v.room)]) (.store (off := 8 *
        v.st.conditions.length) (.head _) (by omega) rfl _ _) (.single clear7)).trans
          ((Changes.read (rs := [(j.pl.vm + 352, 24)]) (.store (off := 8) (.head _) (by decide)
            (BitVec.add_assoc _ _ _).symm _ _) (.single clear3)).trans link')
    · rw [mem]
      exact h.extend spent cheap stack room
  have all : v.room = v.st.conditions.length := by omega
  rw [all] at size own7
  have b1small : v.st.conditions.length < 2 ^ 32 := by omega
  refine Served.block (blocks.grows known.self user (by omega) b.stage.kept run self new
    engine.read base_ len size (by omega)) fun w ⟨m1, k1, at1, w0, w3, w1, w7, w6⟩ => ?_
  have b1 := b.turn k1
  have spent1 := spent_so_far h (by omega) b1.stage.effect
  have source : Source j.p j.H ⟨v.a.sp - word 80, depth, layout.top⟩ m1 v.conds
      (8 * v.st.conditions.length) := by
    have own := own7.callee (k := 80) (d := depth) (top := 128) (wide spent) deep (by omega)
    exact ⟨own.read, own.safe.mono fun _ x => x.grown k1.effect.grown, own.off⟩
  have left := h.rich
  have paid := spent.grown.room
  refine k1.grow known.grows at1 known.body low blocks.canonical.2 known.type w0 ⟨w3, w1, w7⟩
    b1small w6 source (fun k more wide le => by
      have := fee _ k few more wide le
      have := j.hoard_grow (weight := v.st.validationWeight) (n := v.room) (k := k) (by omega)
        (by omega)
      rw [all] at this left
      omega) (of_decide_eq_true rfl) (by decide) fun u cap run2 k2 u3 u1 _ regrown => ?_
  have pay := fee _ cap few regrown.size.1 regrown.wide regrown.size.2
  have pay : cost + j.H.charge (8 * cap) ≤ j.fee + j.growth * (cap - v.room) := by
    rw [all]
    omega
  have b2 := (b.stage.turn k2).weaken (more := cost + j.H.charge (8 * cap)) (by omega)
  have spent2 := spent_so_far h (by omega) b2.effect
  have full2 := wide spent2
  have own : GoOwned j.p j.H v.a v.I (u.regs 0) (8 * cap) u.mem :=
    .fresh (wide spent1) regrown.read regrown.write regrown.free regrown.live
  have own3' : GoOwned j.p j.H v.a v.I (j.pl.vm + 352) 24 u.mem :=
    (h.holds.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])).after spent2.grown
  have frame2 := b2.kept.frame
  have gap3 {off : Nat} (fits : off + 8 ≤ 128) :
      Clear [(j.pl.vm + 352, 24)] (v.a.sp - word 80 + word off) 8 :=
    .single (slot_clear h deep full2 frame2 own3' fits)
  have store (x : Memory) (off : Nat) (fits : off + 8 ≤ 24) (a w : Word)
      (at_ : a = j.pl.vm + 352 + word off) :
      Changes [(j.pl.vm + 352, 24)] x (storeLE 8 x a w) := .store (.head _) fits at_ _ _
  have capped := store u.mem 16 (by decide) (j.pl.vm + 368) (word cap)
    (BitVec.add_assoc j.pl.vm 352 (word 16)).symm
  have moved := capped.trans (store _ 0 (by decide) (j.pl.vm + 352) (u.regs 0)
    (BitVec.add_zero _).symm)
  have flag := known.quiet.now frame2
  have copied : ∀ i < 8 * v.st.conditions.length,
      u.mem (u.regs 0 + word i) = m (v.conds + word i) := by
    intro i lt
    refine (regrown.copied i lt).trans ?_
    refine (h.holds.others h.frame top.ge spent1 [1, 5] (i := 7)
      (q := (v.conds, 8 * v.room)) (fun r mem => ?_) rfl (by decide)).1 _ (hits_offset (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨5, by simp, rfl⟩
  refine Served.block (blocks.renews known.self user canonical b2.kept run2 rfl u3 u1
    engine.write (own.write.field (8 * v.st.conditions.length) 8
      (by have := regrown.size.1; omega)) (user.read (known.quiet.1.mono fun _ h => h.1)) ?_ ?_ ?_)
    fun z ⟨run3, nil, mem⟩ => .done ⟨by rwa [up] at run3, nil, ?_⟩
  · exact (capped.read (.single fun i lt => own3'.apart _ (known.quiet.1.2 i lt).2)).trans flag
  · exact (moved.read (gap3 (off := 64) (by decide))).trans
      (b2.kept.holds (64, 8, condWord c v.st.conditions) (by simp))
  · refine (Changes.read (rs := [(u.regs 0, 8 * cap)]) (.store (off := 8 * v.st.conditions.length)
      (.head _) (by have := regrown.size.1; omega) rfl _ _)
        (.single (slot_clear h deep full2 frame2 own (by decide)))).trans ?_
    exact ((moved.trans (store _ 8 (by decide) _ _
      (BitVec.add_assoc j.pl.vm 352 (word 8)).symm)).read (gap3 (by decide))).trans
        (b2.kept.holds (80, 8, link) (by simp))
  · rw [mem]
    have size1 := regrown.size
    exact h.regrow spent2 pay ⟨by omega, by omega⟩ (stacked full2 (b.turn k2).holds) own
      (fun i lt live => regrown.free i lt (spent1.grown.live _ live)) copied regrown.lined
      regrown.size.1 (by have := regrown.size.2; omega)

end BtcLean.Impl.ISA.X86.OpIf
