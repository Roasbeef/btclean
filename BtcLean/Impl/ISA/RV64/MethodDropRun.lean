import BtcLean.Impl.ISA.RV64.MethodDropBlocks

/-!
  # btcd's DropN on RV64

  The opcodes DROP and 2DROP call DropN with the numbers one and two.

  Checked claims:
  * For every positive number the run removes that many items from the top of
    the stack and returns nil.
  * If the stack has fewer items, the run returns a script error for an invalid
    stack operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Drop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

/-- The loop removes the remaining items. -/
theorem loop
    (b : StackStage p H layout (ranges stk main slots) sp g depth I start first stk main slots
      [(64, 8, stk), (0, 8, link)] 0 xs s.mem)
    (code : Linked p I start (here, btcdRV64DropN)) (needs : StackNeeds p lib H I start)
    (deep : 192 ≤ depth) (even : link &&& ~~~1 = link)
    (run : Runs (here + 110) sp g s) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 k) (small : k < 2 ^ 31)
    (room : H.charge 24 ≤ H.room first) :
    Served p lib (fun t => MethodEnd p H layout sp g link depth I start first stk main slots t
      (StackMoves.drops k xs)) s := by
  induction k generalizing xs s with
  | zero =>
    refine .block (stops b code even run count) fun t ⟨run, same, r10, r11⟩ => .done ?_
    rw [StackMoves.drops]
    exact ⟨run, r10, r11, by rw [same]; exact b.forget nofun⟩
  | succ k ih =>
    refine .block (asks b code run at_ count small) fun u ⟨m, b, at_, r10, r11⟩ => ?_
    refine b.nip at_ needs deep (by decide) r10 r11 (by omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
      fun t eq run fault next => ?_
    · obtain rfl := StackMoves.nip_top eq
      refine .block (counts next code run popped.fine.1) fun u ⟨same, run, r10, r11⟩ => ?_
      exact ih (by rw [same]; exact next.forget (by simp)) run r10 r11 (by omega)
    obtain rfl := StackMoves.nip_empty eq
    refine .block (fails (next.stage.forget (by simp)) code even run fault.ne_nil)
      fun v ⟨run, same, r10, r11⟩ => .done ⟨run, ?_⟩
    rw [StackMoves.drops, r10, r11, same]
    exact ⟨fault, by simpa using next.stage.forget (l' := []) nofun⟩

/-- DropN removes `k` items from the top, or it returns an error. -/
theorem drop_run (enter : GoEnter p H depth 24 here btcdRV64DropN I start s)
    (code : Linked p I start (here, btcdRV64DropN)) (needs : StackNeeds p lib H I start)
    (deep : 248 ≤ depth) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 k) (some' : 0 < k) (small : k < 2 ^ 31)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 2) stk main slots 16 s.mem t (StackMoves.drops k xs)) s :=
  method_run (L := layout) (d := depth - 56) enter (show 56 + (depth - 56) ≤ depth by omega)
    (by decide) owned holds fun _ run b =>
      .block (opens b code run rfl at_ count some' small)
        fun _ ⟨b, run, r10, r11⟩ => loop b code needs (by omega) enter.even run r10 r11 small room

end BtcLean.Impl.ISA.RV64.Method.Drop
