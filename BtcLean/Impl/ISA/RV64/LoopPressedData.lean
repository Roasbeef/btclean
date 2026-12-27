import BtcLean.Impl.ISA.RV64.DataGrow
import BtcLean.Impl.ISA.RV64.LoopPressedBlock
import BtcLean.Impl.ISA.RV64.LoopPush

/-!
  # The data pushes of the dispatcher in the loop with more than 1,000 items

  Checked claims:
  * At the block of a data push the memory meets the premises of its code.
  * The dispatcher returns from every data push and leaves more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Method (Roaming StackStage)
open BtcLean.Impl.ISA.RV64.Method.DataPush (Pushed layout saves)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {depth cost d : Nat} {v : Visit} {J : Word → Prop}
  {off back : Nat} {op : UInt8} {s t : State}

/-- At a block the memory meets the premises for a table that can move. The block of the data
pushes saves the engine first. -/
theorem PressedSpot.opened (h : PressedSpot j v J off s) :
    ∃ items : List Item, 1000 < items.length ∧
      GoOwned j.p j.H ⟨v.a.sp - word 104, j.need, layout.top⟩ J (j.pl.vm + 288) 24 s.mem ∧
      Roaming j.p j.H layout [] (v.a.sp - word 104) v.g j.need J s.mem s.mem (j.pl.vm + 288)
        j.pl.main j.pl.rows j.pl.main j.pl.rows
        (saves j.pl.vm (readLE s.mem (v.a.sp - word 104) 8)) 0 items
        (storeLE 8 s.mem (v.a.sp - word 104 + word 112) j.pl.vm) := by
  have g : Poised (j.under 104) v s.mem := h.poised
  have c := h.crammed
  have deep : j.need + 104 ≤ v.a.depth := g.area.1
  have top := g.area.2
  have low : 104 + j.need ≤ v.a.depth := by omega
  have fits : layout.top ≤ 104 + v.a.top := by rw [top]; decide
  have frame := g.frame.fewer c.less c.guard
  have wide : Poised j v s.mem := { g with area := ⟨by omega, top⟩ }
  obtain ⟨items, _, many, owned, holds, header⟩ := Packed.table c wide le_rfl le_rfl
  have kept : Method.Kept j.p j.H layout (v.a.sp - word 104) v.g j.need J s.mem s.mem
      [(0, 8, readLE s.mem (v.a.sp - word 104) 8)] 0 s.mem := by
    refine ⟨frame.callee low fits (by decide), .refl, fun q mem => ?_, fun q mem => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact congrArg (readLE s.mem · 8) (BitVec.add_zero _)
    · obtain rfl := List.mem_singleton.mp mem
      exact show 0 + 8 ≤ layout.top by decide
  have next := kept.save (w := j.pl.vm) (x := j.pl.vm) 112 8 (of_decide_eq_true rfl) (by decide)
    (Scan.read_eight _ _ _)
  exact ⟨items, many, header.callee frame low fits, ⟨StackStage.turn (cost := 0) (more := 0)
    ⟨⟨kept, .refl⟩, owned.callee frame low fits, holds, fun _ mem => .tail _ mem⟩ next, nofun⟩⟩

/-- What a data push leaves is the result of the dispatcher. -/
theorem PressedSpot.closed (h : PressedSpot j v J off s) (resumes : Resumes back)
    (run : Method.Runs (btcdRV64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g t)
    (done : Pushed j.p j.H (v.a.sp - word 104) v.g j.need J s.mem s.mem j.pl.vm
      (readLE s.mem (v.a.sp - word 104) 8) j.pl.main j.pl.rows j.fee t.mem) :
    PressedLeave j v s t := by
  have g : Poised (j.under 104) v s.mem := h.poised
  have c := h.crammed
  have deep : j.need + 104 ≤ v.a.depth := g.area.1
  obtain ⟨qs, main, slots, cost, ys, le, many, r⟩ := done
  have frame := g.frame.fewer c.less c.guard
  have link := r.stage.stage.kept.holds _ (.tail _ (.head _))
  have effect := (r.stage.stage.shed r.free).effect
  refine ⟨back, resumes, run, ?_, Method.Overfull.spent (n := 40) (J := J) ⟨⟨_, many,
    lt_of_le_of_lt r.stage.holds.room r.stage.owned.small, r.stage.holds.count⟩, ?_⟩ le_rfl
    { g with area := ⟨by omega, g.area.2⟩ } c _⟩
  · exact (congrArg (readLE t.mem · 8) (BitVec.add_zero _)).symm.trans link
  refine (frame.rise (k := 104) (by omega) effect fun q mem => ?_).weaken le
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, List.mem_append_left _ mem, .refl q⟩
  simp only [Method.Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_append_right _ (.head _), ?_⟩
  rw [show v.a.sp - word 104 + word (104 + 8) = v.a.sp + 8 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact .refl _

/-- The dispatcher returns from every data push. -/
theorem pressed_data (h : PressNeeds j lib depth cost d) (small : op.toNat ≤ 78) :
    Presses (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  intro v J s same e
  subst same
  have known := fun I m x => LoopImage.dispatches (G := h.ground I m) (h.image I m x)
  have deep := h.deep
  refine pressed_inline (j := j) known (data_opcode small).1 (fun ⟨pc, r, m⟩ spot => ?_) e
  obtain rfl : pc = _ := spot.run.pc
  obtain ⟨⟨_, sp, g⟩, regs, poised, c⟩ := id spot
  dsimp only at sp g regs poised c
  have code := (known _ _ c.extra).code
  obtain ⟨self, _, ptr, len, cap⟩ := regs.same (by rintro e; rw [e] at small; simp at small)
    (by rintro e; rw [e] at small; simp at small)
  have six : r 6 = wide v.op := by
    obtain ⟨q, _, all⟩ := regs
    rw [all 6 (by decide), settled, (data_opcode small).2.2]
    rfl
  obtain ⟨items, many, header, stage⟩ := spot.opened
  have low := stage.stage.stage.kept.frame.held
  have area : Span j.p.writable (v.a.sp - word 104) 152 := low.base low.write
  refine .block (data_fork code.2.2 code.1 sp area
    stage.stage.stage.kept.frame.aligned) fun ⟨_, r1, m1⟩ ⟨pc1, regs1, mem1⟩ => ?_
  dsimp only at pc1 regs1 mem1
  subst regs1
  rw [self] at mem1
  change m1 = storeLE 8 m (v.a.sp - word 104 + word 112) j.pl.vm at mem1
  subst mem1
  by_cases zero : r1 6 = 0
  · rw [ite_eq_left zero] at pc1
    exact (Method.DataPush.empty_crowded (bulk := j.fee) (h.grow c.extra) code (by omega) stage
      header ⟨pc1, sp, g⟩ self many c.size (fun k le => by have := h.price k le; omega)
      poised.enough).mono fun t ⟨run, done⟩ => spot.closed (by decide +kernel) run done
  · rw [ite_eq_right zero] at pc1
    exact (Method.DataPush.bytes_crowded (bulk := j.fee) (h.grow c.extra) code (by omega) stage
      header ⟨pc1, sp, g⟩ self ⟨ptr, len, cap⟩ many c.size
      (fun k le => by have := h.price k le; omega) poised.enough).mono
      fun t ⟨run, done⟩ => spot.closed (by decide +kernel) run done

end BtcLean.Impl.ISA.RV64.Loop
