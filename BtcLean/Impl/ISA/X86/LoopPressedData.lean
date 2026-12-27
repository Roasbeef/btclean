import BtcLean.Impl.ISA.X86.DataGrow
import BtcLean.Impl.ISA.X86.LoopPressedBlock
import BtcLean.Impl.ISA.X86.LoopPush

/-!
  # The data pushes of the dispatcher in the loop with more than 1,000 items

  Checked claims:
  * At the block of a data push the memory meets the premises of its code.
  * The dispatcher returns from every data push and leaves more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {f : Fees} {d : Nat} {v : Visit} {J : Word → Prop}
  {off back n : Nat} {op : UInt8} {s t : State}

/-- At a block the memory meets the premises for a table that can move. -/
theorem AtSpot.opened (h : AtSpot j v off s) (c : Crammed j v J s.mem) :
    ∃ items : List Item, 1000 < items.length ∧
      GoOwned j.p j.H ⟨v.a.sp - word 104, j.need, DataPush.layout.top⟩ J (j.pl.vm + 288) 24 s.mem ∧
      Roaming j.p j.H DataPush.layout [] (v.a.sp - word 104) v.g j.need J s.mem s.mem
        (j.pl.vm + 288) j.pl.main j.pl.rows j.pl.main j.pl.rows (DataPush.spilled j.pl.vm v.data) 0
        items s.mem := by
  have g : Poised (j.under 104) v s.mem := h.poised
  have deep : j.need + 104 ≤ v.a.depth := g.area.1
  have top := g.area.2
  have low : 104 + j.need ≤ v.a.depth := by omega
  have fits : DataPush.layout.top ≤ 104 + v.a.top := by rw [top]; decide
  have frame := g.frame.fewer c.less c.guard
  have wide : Poised j v s.mem := { g with area := ⟨by omega, top⟩ }
  obtain ⟨items, _, many, owned, holds, header⟩ := Packed.table c wide le_rfl le_rfl
  refine ⟨items, many, header.callee frame low fits, ⟨⟨⟨?_, .refl⟩, owned.callee frame low fits,
    holds, fun _ mem => .tail _ mem⟩, nofun⟩⟩
  refine ⟨frame.callee low fits (by decide), .refl, fun q mem => ?_, fun q mem => ?_⟩
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  · rcases mem with rfl | rfl | rfl | rfl
    · exact h.spilled.vm
    · exact h.spilled.ptr
    · exact h.spilled.len
    · exact h.spilled.cap
  · rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-- What a data push leaves is the result of the dispatcher. -/
theorem AtSpot.closed (h : AtSpot j v off s) (c : Crammed j v J s.mem) (resumes : Resumes back n)
    (run : Runs (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g t)
    (done : DataPush.Pushed j.p j.H (v.a.sp - word 104) v.g j.need J s.mem s.mem j.pl.vm j.pl.main
      j.pl.rows j.fee t.mem) : PressedLeave j v s t := by
  have g : Poised (j.under 104) v s.mem := h.poised
  have deep : j.need + 104 ≤ v.a.depth := g.area.1
  obtain ⟨qs, main, slots, l, cost, ys, le, many, r⟩ := done
  have frame := g.frame.fewer c.less c.guard
  have effect := (r.stage.stage.shed r.free).effect
  refine ⟨back, n, resumes, run, Overfull.spent (n := 40) (J := J) ⟨⟨_, many,
    lt_of_le_of_lt r.stage.holds.room r.stage.owned.small, r.stage.holds.count⟩, ?_⟩ le_rfl
    { g with area := ⟨by omega, g.area.2⟩ } c _⟩
  refine (frame.lift (k := 104) (by omega) effect fun q mem => ?_).weaken le
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, List.mem_append_left _ mem, .refl q⟩
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_append_right _ (.head _), ?_⟩
  rw [show v.a.sp - word 104 + word (104 + 8) = v.a.sp + 8 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact .refl _

/-- The dispatcher returns from every data push. -/
theorem pressed_data (h : PressNeeds j lib f d) (small : op.toNat ≤ 78) :
    Presses (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  intro v J s same e
  subst same
  have known := fun I m x => (h.image I m x).dispatches
  have deep := h.deep
  have at_ := (data_opcode small).1
  by_cases zero : v.op.toNat = 0
  · rw [ite_eq_left zero] at at_
    refine pressed_inline (j := j) known at_ (fun s spot c => ?_) e
    obtain ⟨items, many, header, r⟩ := spot.opened c
    exact (DataPush.empty_crowded (bulk := j.fee) (h.grow spot.user c.extra)
      (known _ _ c.extra).code (by omega) r header spot.run spot.args.1 many c.size
      (fun k le => by have := h.price k le; omega) spot.poised.enough).mono
      fun t ⟨run, done⟩ => spot.closed c (n := 0) (by decide +kernel) run done
  rw [ite_eq_right zero] at at_
  refine pressed_inline (j := j) known at_ (fun s spot c => ?_) e
  obtain ⟨items, many, header, r⟩ := spot.opened c
  exact (DataPush.bytes_crowded (bulk := j.fee) (h.grow spot.user c.extra) (known _ _ c.extra).code
    (by omega) r header spot.run spot.args.1 spot.args.2.2 many c.size
    (fun k le => by have := h.price k le; omega) spot.poised.enough).mono
    fun t ⟨run, done⟩ => spot.closed c (n := 0) (by decide +kernel) run done

end BtcLean.Impl.ISA.X86.Loop
