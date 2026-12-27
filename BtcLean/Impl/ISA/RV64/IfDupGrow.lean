import BtcLean.Impl.ISA.RV64.IfDupGrowBlocks
import BtcLean.Impl.ISA.RV64.IfDupRun
import BtcLean.Impl.ISA.RV64.MethodGrowNeeds
import BtcLean.Impl.ISA.RV64.MethodRoam

/-!
  # OP_IFDUP on a stack with more than 1,000 items on RV64

  Checked claims:
  * OP_IFDUP returns nil, and the stack has more than 1,000 items. If the table
    has no room for the copy, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.RV64.Method.IfDup

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Loop (item_kept)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm old : Word}
  {depth rows d bulk : Nat} {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}

/-- OP_IFDUP on a stack with more items than the limit. -/
theorem if_dup_crowded (enter : GoEnter p H depth 48 here btcdRV64OpIfDup I start s)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (needs : GrowNeeds p lib H d I start)
    (deep : 128 + d ≤ depth) (at_ : s.regs 14 = vm)
    (owned : Owned p H ⟨s.regs 2, depth, 48⟩ I (vm + 288) old rows s.mem)
    (holds : Holds s.mem (vm + 288) old rows xs)
    (items : ∀ x ∈ xs, x.At p I s.mem)
    (header : GoOwned p H ⟨s.regs 2, depth, 48⟩ I (vm + 288) 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30) (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Crowded H (s.regs 2) (vm + 288) old rows 40 bulk s.mem t)
      s := by
  refine crowded_run (L := layout) (d := depth - 128) enter
    (show 128 + (depth - 128) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => ?_
  cases xs with
  | nil => simp at many
  | cons x rest =>
    refine .block (reads r.stage code run rfl at_) fun u ⟨k, run, l, r9⟩ => ?_
    have next := r.stage.turn k
    have ⟨read, view, _⟩ := item_kept (heap := u.mem) (J := I) (items x (.head _))
      fun x mine =>
      ⟨mine, (k.frame.same x mine).trans (enter.frame.same x mine).symm⟩
    have short := (items x (.head _)).2.2.1
    refine (scan (next.forget fun q mem => List.mem_cons_of_mem _ mem).stage code run l r9
      (by omega) (Nat.zero_add _) (read.mono fun _ h => h.1)
      fun k h => by simpa using view k h).bind fun u ⟨run, same, l⟩ => ?_
    rw [← same] at next
    by_cases value : castToBool x.bytes
    · rw [ite_eq_left value] at run
      by_cases fits : (x :: rest).length < rows
      · exact Served.block (pushes (next.forget fun q mem => List.mem_cons_of_mem _ mem) code
          needs.quiet enter.even run (l value) fits) fun v ⟨run, r10, b⟩ =>
            .done ⟨run, r10, [], old, rows, _, _, x :: x :: rest, Nat.zero_le _,
              by rw [List.length_cons]; omega, b, nofun⟩
      have full : (x :: rest).length = rows := by have := next.holds.room; omega
      refine Served.block (asks next code run (l value) full (by omega))
        fun v ⟨m, k1, at_, v10, sizes, type⟩ => ?_
      refine next.grow needs.grows k1 at_ needs.jump needs.body needs.type (by omega)
        (by decide) v10 sizes type large.1 large.2 (fun k le => by have := price k le; omega)
        (of_decide_eq_true rfl) (by decide) fun w cap run w11 w12 grown => ?_
      have lined := grown.stage.owned.lined.1
      refine Served.block (renews grown.stage.stage code needs.quiet run rfl w11 w12
        (header.after grown.stage.stage.effect.grown) lined (.head _))
        fun y ⟨run, regs, l, c, e, words⟩ => ?_
      have moved := grown.roams (qs := []) nofun header large.2 c e words
      have size := grown.size
      refine Served.block (appends moved.stage code needs.quiet enter.even run (full ▸
        regs) l (by omega)) fun z ⟨run, r10, b⟩ => .done ⟨run, r10, _, _, _, _, _,
          x :: x :: rest, ?_, by rw [List.length_cons]; omega, b, moved.free⟩
      have := price cap size.2
      omega
    rw [ite_eq_right value] at run
    have last := next.forget (l' := [(0, 8, _)]) fun q mem => List.mem_cons_of_mem _ mem
    refine Served.block (ends last.stage code enter.even run)
      fun v ⟨run, same, r10⟩ => .done ⟨run, r10, [], old, rows, _, _, x :: rest, Nat.zero_le _,
        many, by rw [same]; exact last, nofun⟩

end BtcLean.Impl.ISA.RV64.Method.IfDup
