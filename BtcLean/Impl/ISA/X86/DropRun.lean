import BtcLean.Impl.ISA.X86.DropBlocks

/-!
  # btcd's DropN on x86-64

  The opcodes DROP and 2DROP call DropN with the numbers one and two.

  Checked claims:
  * For every positive number the run removes that many items from the top of
    the stack and returns nil.
  * If the stack has fewer items, the run returns a script error for an invalid
    stack operation.
-/

namespace BtcLean.Impl.ISA.X86.Drop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

/-- The loop removes the remaining items. -/
theorem loop
    (b : StackStage p H layout (ranges stk main slots) sp g depth I start first stk main slots
      [(64, 8, stk), (56, 8, link)] 0 xs s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (deep : 152 + d ≤ depth ∧ 216 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 103) sp g s) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 k) (small : k < 2 ^ 31)
    (room : H.charge 24 ≤ H.room first) :
    Served p lib (fun t => MethodEnd p H layout sp g link depth I start first stk main slots t
      (StackMoves.drops k xs)) s := by
  have user := needs.slices.user
  induction k generalizing xs s with
  | zero =>
    refine .block (stops b code user canonical run count) fun t ⟨run, same, r0, r3⟩ => .done ?_
    rw [StackMoves.drops]
    exact ⟨run, r0, r3, by rw [same]; exact b.forget nofun⟩
  | succ k ih =>
    refine .block (asks b code user (by omega) run at_ count small)
      fun u ⟨m, b, at_, r0, r3⟩ => ?_
    refine b.nip at_ needs deep (by decide) r0 r3 (by omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped b => ?_)
      fun t eq run fault b => ?_
    · obtain ⟨y, xs, rfl⟩ : ∃ y zs, xs = y :: zs := by
        cases xs with
        | nil => simp [StackMoves.nip] at eq
        | cons y zs => exact ⟨y, zs, rfl⟩
      obtain ⟨rfl, rfl⟩ : y = x ∧ xs = ys := by simpa [StackMoves.nip] using eq
      refine .block (counts b code user run popped.fine.1) fun u ⟨same, run, r0, r3⟩ => ?_
      exact ih (by rw [same]; exact b.forget (by simp)) run r0 r3 (by omega)
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y zs => simp [StackMoves.nip] at eq
    subst empty
    refine .block (fails (b.stage.forget (by simp)) code user canonical run fault.ne_nil)
      fun v ⟨run, same, r0, r3⟩ => .done ⟨run, ?_⟩
    rw [StackMoves.drops, r0, r3, same]
    exact ⟨fault, by simpa using b.stage.forget (l' := []) nofun⟩

/-- DropN removes `k` items from the top, or it returns an error. -/
theorem drop_run (enter : GoEnter p H depth 24 here btcdAMD64DropN I start s)
    (code : Linked p I start (here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 k) (some' : 0 < k) (small : k < 2 ^ 31)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 4) stk main slots 16 s.mem t (StackMoves.drops k xs)) s :=
  method_run (L := layout) (d := depth - 56) enter (show 56 + (depth - 56) ≤ depth by omega)
    (by decide) owned holds fun _ run b =>
      .block (opens b code needs.slices.user run at_ count some' small)
        fun _ ⟨b, run, r0, r3⟩ => loop b code needs (by omega) enter.canonical run r0 r3 small room

end BtcLean.Impl.ISA.X86.Drop
