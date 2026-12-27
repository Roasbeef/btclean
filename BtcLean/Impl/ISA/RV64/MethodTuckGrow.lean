import BtcLean.Impl.ISA.RV64.MethodGrowNeeds
import BtcLean.Impl.ISA.RV64.MethodRoam
import BtcLean.Impl.ISA.RV64.MethodTuckGrowBlocks
import BtcLean.Impl.ISA.RV64.MethodTuckRun

/-!
  # Tuck on a stack with more than 1,000 items on RV64

  Checked claims:
  * Tuck returns nil, and the stack has more than 1,000 items. If the table has
    no room for the copy, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {stk old : Word} {depth rows d bulk : Nat}
  {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}

/-- Tuck on a stack with more items than the limit. -/
theorem tuck_crowded (enter : GoEnter p H depth 16 here btcdRV64Tuck I start s)
    (code : Linked p I start (here, btcdRV64Tuck)) (needs : StackNeeds p lib H I start)
    (grows : GrowNeeds p lib H d I start) (deep : 320 ≤ depth ∧ 128 + d ≤ depth)
    (at_ : s.regs 10 = stk) (owned : Owned p H ⟨s.regs 2, depth, 16⟩ I stk old rows s.mem)
    (holds : Holds s.mem stk old rows xs)
    (header : GoOwned p H ⟨s.regs 2, depth, 16⟩ I stk 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30) (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Crowded H (s.regs 2) stk old rows 8 bulk s.mem t) s := by
  have one : H.charge 24 ≤ bulk := price 1 (by omega)
  refine crowded_run (L := layout) (d := depth - 128) enter
    (show 128 + (depth - 128) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => .block (opens r.stage code run rfl at_) fun u ⟨m, b, at_, r10, r11⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r10 r11 (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  swap
  · obtain rfl := StackMoves.nip_empty eq
    simp at many
  obtain rfl := StackMoves.nip_top eq
  refine .block (again next code run popped) fun u ⟨m, b, at_, r10, r11⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r10 r11 (by omega)
    (by simp [saved, Segwit.Avoid, Layout.top]) (by decide) (fun t y zs eq run popped rest => ?_)
    fun t eq run fault next => ?_
  swap
  · obtain rfl := StackMoves.nip_empty eq
    simp at many
  obtain rfl := StackMoves.nip_top eq
  have some' := holds.room
  simp only [List.length_cons] at many some'
  refine .block (pushes (x := x) rest code needs.slices.quiet run popped (by omega))
    fun u ⟨run, r, b⟩ => ?_
  by_cases fits : (x :: zs).length + 1 < rows
  · exact Served.block (ends b code needs.slices.quiet enter.even run r fits)
      fun v ⟨run, r10, _, b⟩ => .done ⟨run, r10, [], old, rows, _, _, _, Nat.zero_le _,
        by simp only [List.length_cons]; omega, b, nofun⟩
  have full : (x :: zs).length + 1 = rows := by
    rw [List.length_cons] at fits ⊢
    omega
  refine Served.block (asks b code needs.slices.quiet run r full (by omega))
    fun v ⟨m, b, at_, v10, sizes, type⟩ => ?_
  refine b.grow grows.grows b.stage.kept.rebase at_ grows.jump grows.body grows.type (by omega)
    (by decide) v10 sizes type large.1 large.2 (fun k le => by have := price k le; omega)
    (of_decide_eq_true rfl) (by decide) fun w cap run w11 w12 grown => ?_
  have lined := grown.stage.owned.lined.1
  refine Served.block (renews grown.stage.stage code needs.slices.quiet run rfl w11 w12
    (header.after grown.stage.stage.effect.grown) lined (.head _)) fun y' ⟨run, l, c, e, words⟩ =>
      ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  refine Served.block (appends moved.stage code needs.slices.quiet enter.even run
    (by rw [List.length_cons, full]; exact l) (by simp only [List.length_cons] at full ⊢; omega))
    fun z ⟨run, r10, b⟩ => .done ⟨run, r10, _, _, _, _, _, _, ?_,
      by simp only [List.length_cons]; omega, b, moved.free⟩
  have := price cap size.2
  omega

end BtcLean.Impl.ISA.RV64.Method.Tuck
