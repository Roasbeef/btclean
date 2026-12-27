import BtcLean.Impl.ISA.X86.StackGrowNeeds
import BtcLean.Impl.ISA.X86.StackRoam
import BtcLean.Impl.ISA.X86.TuckGrowBlocks
import BtcLean.Impl.ISA.X86.TuckRun

/-!
  # Tuck on a stack with more than 1,000 items on x86-64

  Checked claims:
  * Tuck returns nil, and the stack has more than 1,000 items. If the table has
    no room for the copy, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.X86.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {stk old : Word} {depth rows d e bulk : Nat}
  {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}

/-- Tuck on a stack with more items than the limit. -/
theorem tuck_crowded (enter : GoEnter p H depth 16 here btcdAMD64Tuck I start s)
    (code : Linked p I start (here, btcdAMD64Tuck)) (needs : StackNeeds p lib H d I start)
    (grows : GrowNeeds p lib H e I start) (deep : 272 + d ≤ depth ∧ 336 ≤ depth ∧ 128 + e ≤ depth)
    (at_ : s.regs 0 = stk) (owned : Owned p H ⟨s.regs 4, depth, 16⟩ I stk old rows s.mem)
    (holds : Holds s.mem stk old rows xs)
    (header : GoOwned p H ⟨s.regs 4, depth, 16⟩ I stk 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30) (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Crowded p H (s.regs 4) stk old rows 8 bulk s.mem t) s := by
  have user := grows.user
  have one : H.charge 24 ≤ bulk := price 1 (by omega)
  refine crowded_run (L := layout) (d := depth - 120) enter
    (show 120 + (depth - 120) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => .block (opens r.stage code user (by omega) run at_)
      fun u ⟨m, b, at_, r0, r3⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r0 r3 (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  swap
  · obtain rfl := StackMoves.nip_empty eq
    simp at many
  obtain rfl := StackMoves.nip_top eq
  refine .block (again next code user (by omega) run popped) fun u ⟨m, b, at_, r0, r3⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r0 r3 (by omega)
    (by simp [saved, Segwit.Avoid, Layout.top]) (by decide) (fun t y zs eq run popped rest => ?_)
    fun t eq run fault next => ?_
  swap
  · obtain rfl := StackMoves.nip_empty eq
    simp at many
  obtain rfl := StackMoves.nip_top eq
  have some' := holds.room
  simp only [List.length_cons] at many some'
  refine .block (pushes (x := x) rest code user needs.slices.quiet run popped (by omega))
    fun u ⟨run, r, b⟩ => ?_
  by_cases fits : (x :: zs).length + 1 < rows
  · exact Served.block (ends b code user needs.slices.quiet enter.canonical run r fits)
      fun v ⟨run, r0, _, b⟩ => .done ⟨run, r0, [], old, rows, _, _, _, Nat.zero_le _,
        by simp only [List.length_cons]; omega, b, nofun⟩
  have full : (x :: zs).length + 1 = rows := by
    rw [List.length_cons] at fits ⊢
    omega
  refine Served.block (asks b code user needs.slices.quiet (by omega) run r full (by omega))
    fun v ⟨m, b, at_, v0, sizes, type⟩ => ?_
  refine b.grow grows.grows b.stage.kept.rebase at_ grows.body grows.type (by omega) (by decide) v0
    sizes type large.1 large.2 (fun k le => by have := price k le; omega) (of_decide_eq_true rfl)
    (by decide) fun w cap run w3 w1 grown => ?_
  refine Served.block (renews grown.stage.stage code user needs.slices.quiet run rfl w3 w1
    (header.after grown.stage.stage.effect.grown) (.head _)) fun y' ⟨run, l, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  refine Served.block (appends moved.stage code user needs.slices.quiet enter.canonical run
    (by rw [List.length_cons, full]; exact l) (by simp only [List.length_cons] at full ⊢; omega))
    fun z ⟨run, r0, b⟩ => .done ⟨run, r0, _, _, _, _, _, _, ?_,
      by simp only [List.length_cons]; omega, b, moved.free⟩
  have := price cap size.2
  omega

end BtcLean.Impl.ISA.X86.Tuck
