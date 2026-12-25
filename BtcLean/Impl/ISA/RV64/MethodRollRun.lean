import BtcLean.Impl.ISA.RV64.MethodRollBlocks

/-!
  # btcd's RollN on RV64

  The opcode ROLL pops an index and calls RollN with it.

  Checked claims:
  * For an index inside the stack the run moves that item to the top and returns
    nil.
  * For every other index, also a negative one, the run returns a script error
    for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Roll

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {stk main : Word} {depth slots : Nat}
  {I : Word → Prop} {start : Memory} {xs : List Item} {i : Int} {s : State}

/-- RollN moves the item at the index to the top, or it returns an error. -/
theorem roll_run (enter : GoEnter p H depth 24 here btcdRV64RollN I start s)
    (code : Linked p I start (here, btcdRV64RollN)) (needs : StackNeeds p lib H I start)
    (deep : 296 ≤ depth) (at_ : s.regs 10 = stk) (index : ((s.regs 11).truncate 32).toInt = i)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 2) stk main slots 16 s.mem t (StackMoves.moves i 1 xs)) s := by
  refine method_run (L := layout) (d := depth - 104) enter
    (show 104 + (depth - 104) ≤ depth by omega) (by decide) owned holds fun sp run b =>
      .block (asks b code run rfl at_) fun u ⟨m, b, at_, r10, r11⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r10 (by rw [r11, index]) (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  · have less : ys.length < slots := by
      have few := holds.room
      have := StackMoves.nip_length eq
      omega
    refine .block (pushes next code needs.slices.quiet enter.even run popped less)
      fun v ⟨run, r10, r11, last⟩ => .done ⟨run, ?_⟩
    simp only [StackMoves.moves, eq, Option.bind_some]
    exact ⟨r10, r11, last.forget nofun⟩
  refine .block (fails (next.stage.forget (by simp)) code enter.even run fault.ne_nil)
    fun v ⟨run, same, r10, r11⟩ => .done ⟨run, ?_⟩
  simp only [StackMoves.moves, eq, Option.bind_none]
  rw [r10, r11, same]
  exact ⟨fault, by simpa using next.stage.forget (l' := []) nofun⟩

end BtcLean.Impl.ISA.RV64.Method.Roll
