import BtcLean.Impl.ISA.RV64.MethodTuckBlocks

/-!
  # btcd's Tuck on RV64

  The opcode TUCK calls this method.

  Checked claims:
  * For a stack with two items the run puts a copy of the top item below the
    second one and returns nil.
  * For a shorter stack the run returns a script error for an invalid stack
    operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {stk main : Word} {depth slots : Nat}
  {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}

/-- Tuck puts a copy of the top item below the second one, or it returns an
error. -/
theorem tuck_run (enter : GoEnter p H depth 16 here btcdRV64Tuck I start s)
    (code : Linked p I start (here, btcdRV64Tuck)) (needs : StackNeeds p lib H I start)
    (deep : 320 ≤ depth) (at_ : s.regs 10 = stk)
    (owned : Owned p H ⟨s.regs 2, depth, 16⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (free : xs.length < slots)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 2) stk main slots 8 s.mem t (StackMoves.tuck xs)) s := by
  refine method_run (L := layout) (d := depth - 128) enter
    (show 128 + (depth - 128) ≤ depth by omega) (by decide) owned holds fun sp run b =>
      .block (opens b code run rfl at_) fun u ⟨m, b, at_, r10, r11⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r10 r11 (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  · obtain rfl := StackMoves.nip_top eq
    have step := again next code run popped
    refine .block step fun u ⟨m, b, at_, r10, r11⟩ => ?_
    refine b.nip at_ needs (by omega) (by decide) r10 r11 (by omega)
      (by simp [saved, Segwit.Avoid, Layout.top]) (by decide) (fun t y zs eq run popped rest => ?_)
      fun t eq run fault next => ?_
    · obtain rfl := StackMoves.nip_top eq
      simp only [List.length_cons] at free
      have step := pushes (x := x) rest code needs.slices.quiet run popped (by omega)
      refine .block step fun u ⟨run, r, b⟩ => ?_
      exact Served.block (ends b code needs.slices.quiet enter.even run r (by
        rw [List.length_cons]
        omega)) fun v ⟨run, r10, r11, b⟩ => .done ⟨run, r10, r11, b.forget nofun⟩
    obtain rfl := StackMoves.nip_empty eq
    refine .block (fails (next.stage.forget (by simp [saved])) code enter.even (.inr run)
      fault.ne_nil) fun v ⟨run, same, r10, r11⟩ => .done ⟨run, ?_⟩
    simp only [StackMoves.tuck]
    rw [r10, r11, same]
    exact ⟨fault, by simpa using next.stage.forget (l' := []) nofun⟩
  obtain rfl := StackMoves.nip_empty eq
  refine .block (fails (next.stage.forget (by simp)) code enter.even (.inl run) fault.ne_nil)
    fun v ⟨run, same, r10, r11⟩ => .done ⟨run, ?_⟩
  simp only [StackMoves.tuck]
  rw [r10, r11, same]
  exact ⟨fault, by simpa using next.stage.forget (l' := []) nofun⟩

end BtcLean.Impl.ISA.RV64.Method.Tuck
