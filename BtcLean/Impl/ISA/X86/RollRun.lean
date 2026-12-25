import BtcLean.Impl.ISA.X86.RollBlocks

/-!
  # btcd's RollN on x86-64

  The opcode ROLL pops an index and calls RollN with it.

  Checked claims:
  * For an index inside the stack the run moves that item to the top and returns
    nil.
  * For every other index, also a negative one, the run returns a script error
    for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.X86.Roll

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {stk main : Word} {depth slots d : Nat}
  {I : Word → Prop} {start : Memory} {xs : List Item} {i : Int} {s : State}

/-- RollN moves the item at the index to the top, or it returns an error. -/
theorem roll_run (enter : GoEnter p H depth 24 here btcdAMD64RollN I start s)
    (code : Linked p I start (here, btcdAMD64RollN)) (needs : StackNeeds p lib H d I start)
    (deep : 248 + d ≤ depth ∧ 312 ≤ depth) (at_ : s.regs 0 = stk)
    (index : ((s.regs 3).truncate 32).toInt = i)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 4) stk main slots 16 s.mem t (StackMoves.moves i 1 xs)) s := by
  have user := needs.slices.user
  refine method_run (L := layout) (d := depth - 96) enter (show 96 + (depth - 96) ≤ depth by omega)
    (by decide) owned holds fun sp run b => .block (asks b code user (by omega) run at_)
      fun u ⟨m, b, at_, r0, r3⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r0 (by rw [r3, index]) (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped b => ?_)
    fun t eq run fault b => ?_
  · have less : ys.length < slots := by
      have few := holds.room
      have := StackMoves.nip_length eq
      omega
    refine .block (pushes b code user needs.slices.quiet enter.canonical run popped less)
      fun v ⟨run, r0, r3, b⟩ => .done ⟨run, ?_⟩
    simp only [StackMoves.moves, eq, Option.bind_some]
    exact ⟨r0, r3, b.forget nofun⟩
  refine .block (fails (b.stage.forget (by simp)) code user enter.canonical run fault.ne_nil)
    fun v ⟨run, same, r0, r3⟩ => .done ⟨run, ?_⟩
  simp only [StackMoves.moves, eq, Option.bind_none]
  rw [r0, r3, same]
  exact ⟨fault, by simpa using b.stage.forget (l' := []) nofun⟩

end BtcLean.Impl.ISA.X86.Roll
