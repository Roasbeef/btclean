import BtcLean.Impl.ISA.RV64.NumberGrow
import BtcLean.Impl.ISA.RV64.SizeBlocks

/-!
  # OP_SIZE on a stack with more than 1,000 items on RV64

  Checked claims:
  * btcd's function for OP_SIZE calls PushInt with the length of the top item,
    so afterwards the stack has more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Size

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds wides)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {G : Ground} {lib : Library} {vm old : Word} {depth rows d bulk : Nat} {xs : List Item}
  {s : State}

/-- OP_SIZE on a stack with more items than the limit. -/
theorem size_crowded (enter : GoEnter G.p G.H depth 48 here btcdRV64OpSize G.I G.start s)
    (code : Linked G.p G.I G.start (here, btcdRV64OpSize)) (needs : PushCode G lib)
    (grows : GrowNeeds G.p lib G.H d G.I G.start) (deep : 168 + d ≤ depth) (at_ : s.regs 14 = vm)
    (owned : Owned G.p G.H ⟨s.regs 2, depth, 48⟩ G.I (vm + 288) old rows s.mem)
    (holds : Holds s.mem (vm + 288) old rows xs) (items : ∀ x ∈ xs, x.At G.p G.I s.mem)
    (header : GoOwned G.p G.H ⟨s.regs 2, depth, 48⟩ G.I (vm + 288) 24 s.mem)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, G.H.charge 9 + G.H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ G.H.room s.mem) :
    Served G.p lib (fun t => Back s t ∧
      Crowded G.H (s.regs 2) (vm + 288) old rows 40 bulk s.mem t) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 48)
    (rs := wides (vm + 288) old rows) enter (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  have fits : layout.top ≤ 48 + 48 := by decide
  have own := owned.callee (k := 48) (d := depth - 48) (top := layout.top) enter.frame
    (by dsimp only; omega) fits
  have head : GoOwned G.p G.H ⟨s.regs 2 - word layout.frame, depth - 48, layout.top⟩ G.I
      (vm + 288) 24 s.mem :=
    header.callee (k := 48) enter.frame (by dsimp only; omega) fits
  have b : StackStage G.p G.H layout (wides (vm + 288) old rows) _ (s.regs 27) (depth - 48) G.I
    G.start s.mem (vm + 288) old rows _ 0 xs s.mem := ⟨b, own, holds, fun _ mem => .tail _ mem⟩
  cases xs with
  | nil => simp at many
  | cons x rest =>
    refine .block (measures b code run rfl at_) fun u ⟨m, k, enters, r10, r11⟩ => ?_
    have short := (items x (.head _)).2.2.1
    have b := b.turn k
    have frame := b.stage.kept.frame
    have ⟨own, holds⟩ := b.object enters (d := depth - 48) (top := 24) le_rfl (by decide)
    have head := head.after k.effect.grown
    have head' := head.enter (d := depth - 48) (top := 24) frame le_rfl
      (show 24 ≤ layout.top by decide)
    have at2 : u.regs 2 = s.regs 2 - word layout.frame := enters.run.stack
    refine (NumberPush.push_crowded (n := x.bytes.length) (enters.enter frame needs.text
      (d := depth - 48) (slots := 24) le_rfl (by decide) (by decide)) needs grows (by omega) r10
      (by rw [r11, BitVec.ofInt_natCast]) (by omega) own holds
      (by rw [at2, enters.mem]; exact head') many large price
      (by have := k.effect.grown.room; rw [enters.mem]; omega)).bind
      fun t ⟨back, _, ⟨many, effect⟩⟩ => ?_
    have last := b.stage.visit enters effect (fun q mem => ⟨q, mem, .refl q⟩)
      (fun q mem => by
        simp only [wides, ScriptStack.ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact head
        · exact b.owned.count
        · exact b.owned.array) (of_decide_eq_true rfl) (by decide)
    refine Served.block (ends last code enter.even (enters.back back))
      fun w ⟨run, same, r10⟩ => .done ?_
    rw [← same] at last many
    have ⟨back, effect⟩ := close last run
    exact ⟨back, r10, many, effect.weaken (by omega)⟩

end BtcLean.Impl.ISA.RV64.Method.Size
