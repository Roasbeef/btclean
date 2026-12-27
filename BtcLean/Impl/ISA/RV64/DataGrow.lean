import BtcLean.Impl.ISA.RV64.DataGrowBlocks
import BtcLean.Impl.ISA.RV64.MethodGrowNeeds
import BtcLean.Impl.ISA.RV64.MethodRoam

/-!
  # The data pushes of the dispatcher with more than 1,000 items on RV64

  Checked claims:
  * After OP_0 or a data push the stack has more than 1,000 items. If the table
    has no room for the item, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.RV64.Method.DataPush

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm link old : Word}
  {depth rows d bulk : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {s : State}

/-- The dispatcher after a push that found too many items. It still has the link of its caller. -/
def Pushed (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (vm link old : Word) (rows bulk : Nat) (m : Memory) : Prop :=
  ∃ qs main slots cost ys, cost ≤ bulk ∧ 1000 < ys.length ∧
    Roaming p H layout qs sp g depth I start first (vm + 288) old rows main slots (saves vm link)
      cost ys m

/-- A data push on a stack with more items than the limit. -/
theorem bytes_crowded (needs : GrowNeeds p lib H d I start)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (deep : d ≤ depth)
    (b : Roaming p H layout [] sp g depth I start first (vm + 288) old rows old rows
      (saves vm link) 0 xs s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 first)
    (run : Runs (here + 242) sp g s) (at_ : s.regs 10 = vm) (r : Bytes x s.regs)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first) :
    Served p lib (fun t => Runs (here + 392) sp g t ∧
      Pushed p H sp g depth I start first vm link old rows bulk t.mem) s := by
  by_cases fits : xs.length < rows
  · refine .block (bytes_fits b.stage code run at_ r fits (by omega))
      fun u ⟨run, row, r, same⟩ => ?_
    exact .block (bytes_appends (same ▸ b.stage) code needs.quiet run row r fits)
      fun t ⟨run, b⟩ => .done ⟨run, [], old, rows, 0, _, Nat.zero_le _,
        by rw [List.length_cons]; omega, b, nofun⟩
  have full : xs.length = rows := by have := b.stage.holds.room; omega
  refine .block (bytes_asks b.stage code run at_ r full (by omega))
    fun v ⟨m, k, enters, v10, sizes, type⟩ => ?_
  refine b.stage.grow needs.grows k enters needs.jump needs.body needs.type deep (by decide) v10
    sizes type large.1 large.2 (fun k le => by have := price k le; omega) (of_decide_eq_true rfl)
    (by decide) fun w cap run w11 w12 grown => ?_
  have lined := grown.stage.owned.lined.1
  refine .block (bytes_renews grown.stage.stage code needs.quiet run rfl w11 w12
    (header.after grown.stage.stage.effect.grown) lined (.head _))
    fun y ⟨run, row, r, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  refine .block (bytes_appends moved.stage code needs.quiet run (full ▸ row) r (by omega))
    fun z ⟨run, b⟩ => .done ⟨run, _, _, _, _, _, ?_, by rw [List.length_cons]; omega, b,
      moved.free⟩
  have := price cap size.2
  omega

/-- OP_0 on a stack with more items than the limit. -/
theorem empty_crowded (needs : GrowNeeds p lib H d I start)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (deep : d ≤ depth)
    (b : Roaming p H layout [] sp g depth I start first (vm + 288) old rows old rows
      (saves vm link) 0 xs s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 first)
    (run : Runs (here + 100) sp g s) (at_ : s.regs 10 = vm)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first) :
    Served p lib (fun t => Runs (here + 232) sp g t ∧
      Pushed p H sp g depth I start first vm link old rows bulk t.mem) s := by
  by_cases fits : xs.length < rows
  · refine .block (empty_fits b.stage code run at_ fits (by omega)) fun u ⟨run, row, same⟩ => ?_
    exact .block (empty_appends (same ▸ b.stage) code needs.quiet run row fits)
      fun t ⟨run, b⟩ => .done ⟨run, [], old, rows, 0, _, Nat.zero_le _,
        by rw [List.length_cons]; omega, b, nofun⟩
  have full : xs.length = rows := by have := b.stage.holds.room; omega
  refine .block (empty_asks b.stage code run at_ full (by omega))
    fun v ⟨enters, v10, sizes, type⟩ => ?_
  refine b.stage.grow needs.grows b.stage.stage.kept.rebase enters needs.jump needs.body needs.type
    deep (by decide) v10 sizes type large.1 large.2 (fun k le => by have := price k le; omega)
    (of_decide_eq_true rfl) (by decide) fun w cap run w11 w12 grown => ?_
  have lined := grown.stage.owned.lined.1
  refine .block (empty_renews grown.stage.stage code needs.quiet run rfl w11 w12
    (header.after grown.stage.stage.effect.grown) lined (.head _))
    fun y ⟨run, row, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  refine .block (empty_appends moved.stage code needs.quiet run (full ▸ row) (by omega))
    fun z ⟨run, b⟩ => .done ⟨run, _, _, _, _, _, ?_, by rw [List.length_cons]; omega, b,
      moved.free⟩
  have := price cap size.2
  omega

end BtcLean.Impl.ISA.RV64.Method.DataPush
