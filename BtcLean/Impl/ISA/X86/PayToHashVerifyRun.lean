import BtcLean.Impl.ISA.X86.PayToHashAbstractRun
import BtcLean.Impl.ISA.X86.PayToHashEqualRun
import BtcLean.Impl.ISA.X86.PayToHashVerify

/-!
  # btcd's EQUALVERIFY opcode on x86-64

  Checked claims:
  * The answer that an opcode pushed is an item for the next pop.
  * Every run with at least two items removes them. It returns nil if they are
    equal and a script error otherwise.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items Pushed written)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm ptr src room cap' slot g : Word}
  {a : StackArea} {depth d fee n cap : Nat} {I : Word → Prop} {start m heap : Memory} {s : State}
  {x y : List UInt8} {bit : Bool}

/-- The pushed answer is an item. -/
theorem pushed_item (h : Pushed p H bit slot m heap) (f : GoFrame p H a g I start m)
    (count : GoOwned p H a I (vm + 296) 8 m) (own : GoOwned p H a I slot 24 heap)
    (low : DisjointRead (vm + 296) 8 slot 24) :
    ∃ ptr room, ItemAt p H a vm heap slot ptr room (Bool.item bit) := by
  cases bit with
  | false =>
    refine ⟨0, 0, .owned own, low, h, by decide, ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
      ⟨by decide, ?_⟩⟩, ?_, ?_⟩ <;> exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | true =>
    obtain ⟨ptr, header, new, stored⟩ := h
    exact ⟨ptr, 1, .owned own, low, header, by decide, .owned (new.owned f), stored,
      (count.miss new.free).flip⟩

/-- Every run of opcodeEqualVerify removes the two top items and checks that
they are equal. -/
theorem equalVerify_run
    (enter : GoEnter p H depth 48 btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify I
      start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 312 + d ≤ depth)
    (r0 : s.regs 0 = record btcdAMD64OpcodesBase 136) (r6 : s.regs 6 = vm)
    (engine : Span p.readable vm 1)
    (items : Items p H ⟨s.regs 4, depth, 48⟩ I s.mem vm main n cap) (more : n + 1 < cap)
    (away : DisjointRead (vm + 288) 24 (main + word (24 * n)) 24)
    (size : readLE s.mem (vm + 296) 8 = word (n + 2))
    (upper : ItemAt p H ⟨s.regs 4, depth, 48⟩ vm s.mem (main + word (24 * (n + 1))) ptr room x)
    (lower : ItemAt p H ⟨s.regs 4, depth, 48⟩ vm s.mem (main + word (24 * n)) src cap' y)
    (heap : H.charge 1 + errorCost H 21 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Checked (x == y) t ∧ readLE t.mem (vm + 296) 8 = word n ∧
      GoEffect p writerAssert H (s.regs 4) (written vm main n ++ [(s.regs 4 + 8, 40)])
        (H.charge 1 + errorCost H 21) s.mem t.mem) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify) ∈
    texts by simp [texts])
  have equal := image.code _ (show (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual) ∈ texts by
    simp [texts])
  have verify := image.code _ (show (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify) ∈
    texts by simp [texts])
  have held := enter.frame.held
  have top : Verify.layout.top ≤ 48 + 48 := by decide
  have fits : 48 + (264 + d) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Verify.layout) (d := 264 + d)
    (rs := written vm main n) enter fits (by decide)
  have items : Items p H ⟨sp, 264 + d, Verify.layout.top⟩ I s.mem vm main n cap := by
    subst down
    exact items.within (k := 48) enter.frame fits top
  have upper : ItemAt p H ⟨sp, 264 + d, Verify.layout.top⟩ vm s.mem
      (main + word (24 * (n + 1))) ptr room x := by
    subst down
    exact upper.callee (k := 48) held fits top
  have lower : ItemAt p H ⟨sp, 264 + d, Verify.layout.top⟩ vm s.mem
      (main + word (24 * n)) src cap' y := by
    subst down
    exact lower.callee (k := 48) held fits top
  have some' : 8 ≤ 264 + d := by omega
  have inner : 8 + (256 + d) ≤ 264 + d := by omega
  refine .block (Verify.enter b.kept code user some' run r0 r6) fun t ⟨m, k, at1, t6⟩ => ?_
  have b := b.turn k
  have ⟨items1, size1⟩ := items.kept k
  have ⟨items2, size2⟩ := items_enter (d := 256 + d) (top := 48) items1 k at1 inner (by decide)
  have left := b.effect.grown.room
  have left' := (b.kept.entered at1 some').effect.grown.room
  refine (equal_run (at1.enter b.kept.frame equal inner (by decide) (by decide)) calls image
    le_rfl t6 engine items2 more (size2.trans (size1.trans size))
    ((upper.kept k).enter k at1 inner (by decide)) ((lower.kept k).enter k at1 inner (by decide))
    (by omega)).bind fun t' ⟨back, u0, u3, count, pushed, effect⟩ => ?_
  have frame := b.kept.frame
  have pushed := pushed.before (b.kept.entered at1 some').effect.grown
  have ⟨e, b⟩ := b.visit (qs := written vm main n) at1 some' effect (fun q mem => mem)
    (fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact items1.count
      exact items1.slot) (of_decide_eq_true rfl) (by decide)
  have clear (off : Nat) (gap : off = 0 ∨ off = 16) :
      Clear (written vm main n ++ [(sp, 40)]) (vm + 288 + BitVec.ofNat 64 off) 8 := fun r mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rcases gap with rfl | rfl <;> rw [BitVec.add_assoc] <;>
        exact DisjointRead.atOffsets vm (by dsimp only; decide)
    · exact (away.storeField off 8 (by omega)).flip
    have source : Source p H ⟨sp, 264 + d, Verify.layout.top⟩ m
        (vm + 288 + BitVec.ofNat 64 off) 8 := by
      rcases gap with rfl | rfl
      · simpa using items1.table.1
      · rw [BitVec.add_assoc]
        exact items1.limit.1
    simpa [word] using b.kept.frame.held.apart (off := 0) source.2.2
      (show 0 + 40 ≤ Verify.layout.top by decide)
  have items3 := items1.after e (by simpa using clear 0 (.inl rfl))
    (by simpa [BitVec.add_assoc] using clear 16 (.inr rfl))
  obtain ⟨o, room', top⟩ := pushed_item pushed frame items1.count items3.slot items1.apart
  have run := at1.back back
  refine Served.block (Verify.ask b.kept code user some' run u0) fun u ⟨at2, v0, v3⟩ => ?_
  have ⟨items4, size4⟩ := items_enter (d := 256 + d) (top := 32) items3 b.kept at2 inner (by decide)
  have left := b.effect.grown.room
  have left' := (b.kept.entered at2 some').effect.grown.room
  refine (abstract_run (at2.enter b.kept.frame verify inner (by decide) (by decide)) calls image
    le_rfl v0 v3 engine items4 (size4.trans count) (top.enter b.kept at2 inner (by decide))
    (by omega)).bind fun w ⟨back, answer, count, effect⟩ => ?_
  have ⟨_, b⟩ := b.visit (qs := [(vm + 296, 8)]) at2 some' effect
    (fun q mem => by rw [List.mem_singleton.mp mem]; exact .head _)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact items3.count)
    (of_decide_eq_true rfl) (by decide)
  refine Served.block (Verify.leave b.kept code user enter.canonical (at2.back back))
    fun z ⟨run, z0, z3, same⟩ => ?_
  rw [← same] at b count
  have ⟨back, effect⟩ := close (b.weaken (more := H.charge 1 + errorCost H 21) (by omega)) run
  exact Served.done ⟨back, by simpa only [Checked, z0, z3] using answer, count, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash
