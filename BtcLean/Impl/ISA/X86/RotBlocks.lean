import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of btcd's RotN on x86-64

  RotN moves the item at one index to the top, several times. The index is 3n
  less one, where n is the argument of the method.
-/

namespace BtcLean.Impl.ISA.X86.Rot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64RotNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨128, 16⟩

/-- The words that the loop keeps: the index, the stack and the return
address. -/
def kept (link stk : Word) (i : Nat) : Segwit.Fields :=
  [(68, 4, (BitVec.ofNat 32 i).zeroExtend 64), (136, 8, stk), (128, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost i k n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The index as the code computes it. -/
theorem index_low {v : Word} (count : v.truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) :
    (((v + v <<< 1).truncate 32).zeroExtend 64 + -1).truncate 32 =
      BitVec.ofNat 32 (3 * n - 1) := by
  have eq : BitVec.ofNat 32 (3 * n - 1) = BitVec.ofNat 32 n + BitVec.ofNat 32 n <<< 1 - 1 := by
    bv_omega
  rw [eq, ← count]
  bv_decide

/-- The method computes the index and goes to the test of its loop. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(128, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64RotN)) (user : Canonical p)
    (run : Runs here (sp + word 128) g s) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (small : n < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk (3 * n - 1))
        cost xs u.mem ∧
      Runs (here + 128) sp g u ∧ u.regs 0 = stk ∧
      (u.regs 3).truncate 32 = BitVec.ofNat 32 n ∧
      (u.regs 1).truncate 32 = BitVec.ofNat 32 (3 * n - 1) := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 128 120 [(128, 8, link)]
  rw [count, count_int small, ite_eq_right (by simp; omega)]
  go_step text run [at_]
  go_put user code h text 136 8 stk rfl
  go_step text run []
  refine h.put user code 68 4 (x := (BitVec.ofNat 32 (3 * n - 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ ((low_half _).trans (index_low count some')))
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, b.turn h, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    at_, count, (low_half _).trans (index_low count some')⟩

/-- The loop is over, and the method returns nil. -/
theorem stops
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64RotN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 128) sp g s)
    (count : (s.regs 3).truncate 32 = 0#32) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧ u.regs 0 = 0 ∧
      u.regs 3 = 0 := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 128 8 link
  refine from_pc run.pc ?_
  go_step text run [count]
  rw [ite_eq_left (by decide)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    by rwa [show readLE s.mem (sp + 128#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The method asks nipN for the item at the index. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64RotN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 128) sp g s) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 (k + 1)) (small : k + 1 < 2 ^ 31)
    (index : (s.regs 1).truncate 32 = BitVec.ofNat 32 i) (low : i < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        ((64, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs m ∧
      Enters btcdAMD64NipNBase (here + 147) sp g m u ∧ u.regs 0 = stk ∧
      ((u.regs 3).truncate 32).toInt = i := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [count]
  rw [count_int small, ite_eq_right (by simp)]
  go_step text run [count]
  refine h.put user code 64 4 (x := (BitVec.ofNat 32 (k + 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ count)
  go_step text run [index]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, by
      simpa [put] using count_int low⟩

/-- The method pushes the removed item and counts it. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      ((64, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64RotN)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 147) sp g s) (item : Nip.Popped x s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 128) sp g u ∧ u.regs 0 = stk ∧
      (u.regs 3).truncate 32 = BitVec.ofNat 32 k ∧ (u.regs 1).truncate 32 = BitVec.ofNat 32 i ∧
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w136 := known% h 136 8 stk
  refine from_pc run.pc ?_
  go_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  go_step text run [w136, b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨h.get user 136 8 (by decide), load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8624304 x item.ptr item.size item.room
  have k' := b.stage.kept
  have w64 := known% k' 64 4 ((BitVec.ofNat 32 (k + 1)).zeroExtend 64)
  have w68 := known% k' 68 4 ((BitVec.ofNat 32 i).zeroExtend 64)
  go_step text 128 run [w64, w68]
  exact ⟨k'.get user 64 4 (by decide), k'.get user 68 4 (by decide), by dsimp only; decide, _,
    .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, by
      simpa [put] using count_down k, by simp [put], b.forget fun _ mem => .tail _ mem⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(128, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64RotN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 147) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 ∧ u.regs 3 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 128 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    by rwa [show readLE s.mem (sp + 128#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Rot
