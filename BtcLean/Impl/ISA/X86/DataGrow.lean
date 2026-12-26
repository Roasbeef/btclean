import BtcLean.Impl.ISA.X86.DataGrowBlocks
import BtcLean.Impl.ISA.X86.StackGrowNeeds
import BtcLean.Impl.ISA.X86.StackRoam

/-!
  # The data pushes of the dispatcher with more than 1,000 items on x86-64

  Checked claims:
  * After OP_0 or a data push the stack has more than 1,000 items. If the table
    has no room for the item, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.X86.DataPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm old : Word}
  {depth rows d bulk : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {s : State}

/-- The dispatcher after a push that found too many items. -/
def Pushed (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (vm old : Word) (rows bulk : Nat) (m : Memory) : Prop :=
  ∃ qs main slots l cost ys, cost ≤ bulk ∧ 1000 < ys.length ∧
    Roaming p H layout qs sp g depth I start first (vm + 288) old rows main slots l cost ys m

/-- A data push on a stack with more items than the limit. -/
theorem bytes_crowded (needs : GrowNeeds p lib H d I start)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (deep : 8 + d ≤ depth ∧ 8 ≤ depth)
    (b : Roaming p H layout [] sp g depth I start first (vm + 288) old rows old rows
      (spilled vm x) 0 xs s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 first)
    (run : Runs (here + 236) sp g s) (at_ : s.regs 0 = vm)
    (r : s.regs 1 = x.ptr ∧ s.regs 7 = word x.bytes.length ∧ s.regs 6 = word x.cap)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first) :
    Served p lib (fun t => Runs (here + 426) sp g t ∧
      Pushed p H sp g depth I start first vm old rows bulk t.mem) s := by
  have user := needs.user
  by_cases fits : xs.length < rows
  · refine .block (bytes_fits b.stage code user run at_ r fits (by omega))
      fun u ⟨run, row, same⟩ => ?_
    exact .block (bytes_appends (same ▸ b.stage) code user needs.quiet run row fits)
      fun t ⟨run, b⟩ => .done ⟨run, [], old, rows, _, 0, _, Nat.zero_le _,
        by rw [List.length_cons]; omega, b, nofun⟩
  have full : xs.length = rows := by have := b.stage.holds.room; omega
  refine .block (bytes_asks b.stage code user deep.2 run at_ full (by omega))
    fun v ⟨enters, v0, sizes, type⟩ => ?_
  refine b.stage.grow needs.grows b.stage.stage.kept.rebase enters needs.body needs.type deep.1
    (by decide) v0 sizes type large.1 large.2 (fun k le => by have := price k le; omega)
    (of_decide_eq_true rfl) (by decide) fun w cap run w3 w1 grown => ?_
  refine .block (bytes_renews grown.stage.stage code user needs.quiet run rfl w3 w1
    (header.after grown.stage.stage.effect.grown) (.head _)) fun y ⟨run, row, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  refine .block (bytes_appends moved.stage code user needs.quiet run (full ▸ row) (by omega))
    fun z ⟨run, b⟩ => .done ⟨run, _, _, _, _, _, _, ?_, by rw [List.length_cons]; omega, b,
      moved.free⟩
  have := price cap size.2
  omega

/-- OP_0 on a stack with more items than the limit. -/
theorem empty_crowded (needs : GrowNeeds p lib H d I start)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (deep : 8 + d ≤ depth ∧ 8 ≤ depth)
    (b : Roaming p H layout [] sp g depth I start first (vm + 288) old rows old rows
      (spilled vm x) 0 xs s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 first)
    (run : Runs (here + 61) sp g s) (at_ : s.regs 0 = vm)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first) :
    Served p lib (fun t => Runs (here + 230) sp g t ∧
      Pushed p H sp g depth I start first vm old rows bulk t.mem) s := by
  have user := needs.user
  by_cases fits : xs.length < rows
  · refine .block (empty_fits b.stage code user run at_ fits (by omega))
      fun u ⟨run, row, same⟩ => ?_
    exact .block (empty_appends (same ▸ b.stage) code user needs.quiet run row fits)
      fun t ⟨run, b⟩ => .done ⟨run, [], old, rows, _, 0, _, Nat.zero_le _,
        by rw [List.length_cons]; omega, b, nofun⟩
  have full : xs.length = rows := by have := b.stage.holds.room; omega
  refine .block (empty_asks b.stage code user deep.2 run at_ full (by omega))
    fun v ⟨enters, v0, sizes, type⟩ => ?_
  refine b.stage.grow needs.grows b.stage.stage.kept.rebase enters needs.body needs.type deep.1
    (by decide) v0 sizes type large.1 large.2 (fun k le => by have := price k le; omega)
    (of_decide_eq_true rfl) (by decide) fun w cap run w3 w1 grown => ?_
  refine .block (empty_renews grown.stage.stage code user needs.quiet run rfl w3 w1
    (header.after grown.stage.stage.effect.grown) (.head _)) fun y ⟨run, row, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  refine .block (empty_appends moved.stage code user needs.quiet run (full ▸ row) (by omega))
    fun z ⟨run, b⟩ => .done ⟨run, _, _, _, _, _, _, ?_, by rw [List.length_cons]; omega, b,
      moved.free⟩
  have := price cap size.2
  omega

end BtcLean.Impl.ISA.X86.DataPush
