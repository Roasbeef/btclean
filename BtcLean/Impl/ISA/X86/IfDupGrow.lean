import BtcLean.Impl.ISA.X86.IfDupGrowBlocks
import BtcLean.Impl.ISA.X86.IfDupRun
import BtcLean.Impl.ISA.X86.StackGrowNeeds
import BtcLean.Impl.ISA.X86.StackRoam

/-!
  # OP_IFDUP on a stack with more than 1,000 items on x86-64

  Checked claims:
  * OP_IFDUP returns nil, and the stack has more than 1,000 items. If the table
    has no room for the copy, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.X86.IfDup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (item_kept)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm old : Word}
  {depth rows d bulk : Nat} {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}

/-- OP_IFDUP on a stack with more items than the limit. -/
theorem if_dup_crowded (enter : GoEnter p H depth 48 here btcdAMD64OpIfDup I start s)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (needs : GrowNeeds p lib H d I start)
    (deep : 128 + d ≤ depth ∧ 128 ≤ depth) (at_ : s.regs 6 = vm)
    (owned : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) old rows s.mem)
    (holds : Holds s.mem (vm + 288) old rows xs)
    (items : ∀ x ∈ xs, x.At p I s.mem)
    (header : GoOwned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30) (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Crowded p H (s.regs 4) (vm + 288) old rows 40 bulk s.mem t)
      s := by
  have user := needs.user
  refine crowded_run (L := layout) (d := depth - 120) enter
    (show 120 + (depth - 120) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => ?_
  cases xs with
  | nil => simp at many
  | cons x rest =>
    refine .block (reads r.stage code user run at_) fun u ⟨k, run, l, r0⟩ => ?_
    have next := r.stage.turn k
    have ⟨read, view, _⟩ := item_kept (heap := u.mem) (J := I) (items x (.head _))
      fun x mine =>
      ⟨mine, (k.frame.same x mine).trans (enter.frame.same x mine).symm⟩
    have short := (items x (.head _)).2.2.1
    refine (scan (next.forget fun q mem => List.mem_cons_of_mem _ mem).stage code user run l r0
      (by omega) (Nat.zero_add _) (read.mono fun _ h => h.1)
      fun k h => by simpa using view k h).bind fun u ⟨run, same, l⟩ => ?_
    rw [← same] at next
    by_cases value : castToBool x.bytes
    · rw [ite_eq_left value] at run
      by_cases fits : (x :: rest).length < rows
      · exact Served.block (pushes (next.forget fun q mem => List.mem_cons_of_mem _ mem) code user
          needs.quiet enter.canonical run (l value) fits) fun v ⟨run, r0, b⟩ =>
            .done ⟨run, r0, [], old, rows, _, _, x :: x :: rest, Nat.zero_le _,
              by rw [List.length_cons]; omega, b, nofun⟩
      have full : (x :: rest).length = rows := by have := next.holds.room; omega
      refine Served.block (asks next code user (by omega) run (l value) full (by omega))
        fun v ⟨m, k1, at_, v0, sizes, type⟩ => ?_
      refine next.grow needs.grows k1 at_ needs.body needs.type (by omega) (by decide) v0 sizes type
        large.1 large.2 (fun k le => by have := price k le; omega) (of_decide_eq_true rfl)
        (by decide) fun w cap run w3 w1 grown => ?_
      refine Served.block (renews grown.stage.stage code user needs.quiet run rfl w3 w1
        (header.after grown.stage.stage.effect.grown) (.head _))
        fun y ⟨run, regs, l, c, e, words⟩ => ?_
      have moved := grown.roams (qs := []) nofun header large.2 c e words
      have size := grown.size
      refine Served.block (appends moved.stage code user needs.quiet enter.canonical run (full ▸
        regs) l (by omega)) fun z ⟨run, r0, b⟩ => .done ⟨run, r0, _, _, _, _, _, x :: x :: rest, ?_,
          by rw [List.length_cons]; omega, b, moved.free⟩
      have := price cap size.2
      omega
    rw [ite_eq_right value] at run
    have last := next.forget (l' := [(layout.frame, 8, _)]) fun q mem => List.mem_cons_of_mem _ mem
    refine Served.block (ends last.stage code user enter.canonical run)
      fun v ⟨run, same, r0⟩ => .done ⟨run, r0, [], old, rows, _, _, x :: rest, Nat.zero_le _, many,
        by rw [same]; exact last, nofun⟩

end BtcLean.Impl.ISA.X86.IfDup
