import BtcLean.Impl.ISA.X86.NumberGrow
import BtcLean.Impl.ISA.X86.SizeBlocks

/-!
  # OP_SIZE on a stack with more than 1,000 items on x86-64

  Checked claims:
  * btcd's function for OP_SIZE calls PushInt with the length of the top item,
    so afterwards the stack has more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.X86.Size

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm old : Word}
  {depth rows d e bulk : Nat} {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}

/-- OP_SIZE on a stack with more items than the limit. -/
theorem size_crowded (enter : GoEnter p H depth 48 here btcdAMD64OpSize I start s)
    (code : Linked p I start (here, btcdAMD64OpSize)) (needs : PushCode p lib H d I start)
    (grows : GrowNeeds p lib H e I start) (deep : 176 + d ≤ depth ∧ 176 + e ≤ depth)
    (at_ : s.regs 6 = vm) (owned : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) old rows s.mem)
    (holds : Holds s.mem (vm + 288) old rows xs) (items : ∀ x ∈ xs, x.At p I s.mem)
    (header : GoOwned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, H.charge 9 + H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Crowded p H (s.regs 4) (vm + 288) old rows 40 bulk s.mem t)
      s := by
  have user := needs.user
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 48)
    (rs := wides (vm + 288) old rows) enter (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  have fits : layout.top ≤ 48 + 48 := by decide
  have own := owned.callee (k := 48) (d := depth - 48) (top := layout.top) enter.frame
    (by dsimp only; omega) fits
  have head : GoOwned p H ⟨s.regs 4 - word layout.frame, depth - 48, layout.top⟩ I (vm + 288) 24
      s.mem :=
    header.callee (k := 48) enter.frame (by dsimp only; omega) fits
  have b : StackStage p H layout (wides (vm + 288) old rows) _ (s.regs 14) (depth - 48) I start
    s.mem (vm + 288) old rows _ 0 xs s.mem := ⟨b, own, holds, fun _ mem => .tail _ mem⟩
  cases xs with
  | nil => simp at many
  | cons x rest =>
    refine .block (measures b code user (by omega) run at_) fun u ⟨m, k, enters, r0, r3⟩ => ?_
    have short := (items x (.head _)).2.2.1
    have b := b.turn k
    have frame := b.stage.kept.frame
    have ⟨own, holds⟩ := b.object enters (d := depth - 56) (top := 24) (by omega) (by decide)
    have hidden := enters.hidden frame (by omega)
    have head := head.after k.effect.grown
    have head' := (head.callee (k := 8) (d := depth - 56) (top := 24) frame
      (by dsimp only; omega) (show 24 ≤ 8 + 96 by decide)).after hidden.grown
    have at4 : u.regs 4 = s.regs 4 - word layout.frame - word 8 := enters.1.stack
    refine (NumberPush.push_crowded (n := x.bytes.length) (enters.enter frame needs.push
      (d := depth - 56) (slots := 24) (by omega) (by decide) (by decide)) needs grows (by omega) r0
      (by rw [r3, BitVec.ofInt_natCast]) (by omega) own holds (at4 ▸ head') many large price
      (by have := (k.effect.grown.trans hidden.grown).room; omega)).bind
      fun t ⟨back, _, ⟨many, effect⟩⟩ => ?_
    have ⟨_, last⟩ := b.stage.visit enters (by omega) effect (fun _ mem => mem)
      (fun q mem => by
        simp only [wides, ScriptStack.ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact head
        · exact b.owned.count
        · exact b.owned.array) (of_decide_eq_true rfl) (by decide)
    refine Served.block (ends last code user enter.canonical (enters.back back))
      fun w ⟨run, same, r0⟩ => .done ?_
    rw [← same] at last many
    have ⟨back, effect⟩ := close last run
    exact ⟨back, r0, many, effect.weaken (by omega)⟩

end BtcLean.Impl.ISA.X86.Size
