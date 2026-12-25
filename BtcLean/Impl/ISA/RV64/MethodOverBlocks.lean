import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.RV64.MethodAppend
import BtcLean.Impl.ISA.RV64.MethodCopyItem
import BtcLean.Impl.ISA.RV64.MethodFault

/-!
  # The blocks of btcd's OverN on RV64

  OverN reads the item at one index and pushes a copy, several times. It returns
  a script error if the stack has no such item.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Over

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Method.Copy (Test Loaded)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64OverNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨136, 16⟩

/-- The words that the loop keeps: the index, the stack and the return
address. -/
def kept (link stk : Word) (n : Nat) : Segwit.Fields :=
  [(80, 4, (BitVec.ofNat 32 n).zeroExtend 64), (144, 8, stk), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost i k n : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {rs : List (Word × Nat)} {l : Segwit.Fields} {s : State}

/-- The index as the code computes it. -/
theorem index_low {v : Word} (count : v.truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) :
    (v <<< 1 + -1).truncate 32 = BitVec.ofNat 32 (2 * n - 1) := by
  have eq : BitVec.ofNat 32 (2 * n - 1) = 2 * BitVec.ofNat 32 n - 1 := by
    bv_omega
  rw [eq, ← count]
  bv_decide

/-- The method computes the index and goes to the test of its loop. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (run : Runs here (sp + word 136) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (small : n < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk (2 * n - 1))
        cost xs u.mem ∧ Runs (here + 120) sp g u ∧ Test stk (2 * n - 1) n u.regs := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 136 128 back
  rv_step text run [count, count_wide small]
  rw [word_int (by omega), ite_eq_right (by simp; omega)]
  rv_step text run [at_]
  rv_put code h text 144 stk rfl
  rv_step text run []
  refine h.put code 80 4 (x := (BitVec.ofNat 32 (2 * n - 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ (index_low count some'))
  rv_step text run []
  exact ⟨_, .refl, b.turn h, ⟨rfl, rfl, run.thread⟩, at_, index_low count some', count⟩

/-- The loop is over, and the method returns nil. -/
theorem stops
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk n) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 120) sp g s) (count : (s.regs 11).truncate 32 = 0#32) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧ u.regs 10 = 0 ∧
      u.regs 11 = 0 := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [count]
  rw [ite_eq_left (by decide)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The method compares the index with the length of the stack. -/
theorem compares
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i)
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (run : Runs (here + 120) sp g s)
    (r : Test stk i (k + 1) s.regs) (small : i < 2 ^ 31 ∧ k + 1 < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        ((84, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs u.mem ∧
      Test stk i (k + 1) u.regs ∧
      (xs.length ≤ i ∧ Runs (here + 204) sp g u ∨
        i < xs.length ∧ Runs (here + 154) sp g u ∧ u.regs 7 = word xs.length) := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r.left, count_wide small.2]
  rw [word_int (by omega), ite_eq_right (by simp)]
  rv_step text run []
  refine h.put code 84 4 (x := (BitVec.ofNat 32 (k + 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ r.left)
  have next := b.turn h
  have few := next.holds.room
  have fit := next.owned.small
  have len : (word xs.length).truncate 32 = BitVec.ofNat 32 xs.length := by simp [word]
  rv_step text run [r.stack, r.index, count_wide small.1]
  refine ⟨⟨Nat.mod_one _, by simpa using next.loads.2.1.2.field 0 1 (by decide)⟩, ?_⟩
  rw [word_int (by omega), ite_eq_right (by simp)]
  rv_step text run [r.stack, next.holds.count, len, r.index,
    count_wide (show xs.length < 2 ^ 31 by omega), count_wide (show i < 2 ^ 31 by omega)]
  refine ⟨next.loads.1, ?_⟩
  rw [word_int (by omega), word_int (by omega)]
  by_cases short : xs.length ≤ i
  · rw [ite_eq_left (by simpa using short)]
    exact ⟨_, .refl, next, ⟨r.stack, r.index, r.left⟩, .inl ⟨short, rfl, run.stack, run.thread⟩⟩
  rw [ite_eq_right (by simpa using short)]
  exact ⟨_, .refl, next, ⟨r.stack, r.index, r.left⟩,
    .inr ⟨by omega, ⟨rfl, run.stack, run.thread⟩, rfl⟩⟩

/-- The method reads the record of the item. -/
theorem reads
    (b : StackStage p H layout rs sp g depth I start first stk main slots l cost (hi ++ x :: lo)
      s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (run : Runs (here + 154) sp g s)
    (r : Test stk n k s.regs) (count : s.regs 7 = word (hi ++ x :: lo).length)
    (index : (s.regs 5).truncate 32 = BitVec.ofNat 32 hi.length) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 260) sp g u ∧
      Loaded stk n k x u.regs := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have few := b.holds.room
  have fit := b.owned.small
  have ⟨above, own, order, item⟩ := b.above
  rw [List.length_append, List.length_cons] at few
  refine from_pc run.pc ?_
  rv_step text run [r.stack, count, index, count_wide (show hi.length < 2 ^ 31 by omega), above,
    own]
  rw [order, ite_eq_right (by decide)]
  rv_step text 260 run [r.stack, b.holds.table, times_24, Nip.below_slot main]
  have inside := (b.owned.slot (d := lo.length) (by omega)).read
  have lined := b.owned.even lo.length
  have read (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 24) :
      DataAccess p.readable (slot main lo.length + word off) 8 :=
    ⟨lined_add lined even, inside.field off 8 fits⟩
  exact ⟨b.loads.2.1, read 0 rfl (by decide), read 8 rfl (by decide), read 16 rfl (by decide), _,
    .refl, rfl, ⟨rfl, run.stack, run.thread⟩, ⟨⟨r.stack, r.index, r.left⟩, item.1, item.2.1,
    item.2.2, rfl, rfl⟩⟩

/-- The method pushes the copy and counts it. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      ((84, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk n) cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (quiet : Quiet p I start)
    (run : Runs (here + 260) sp g s) (r : Loaded stk n (k + 1) x s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 120) sp g u ∧ Test stk n k u.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk n) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  obtain rfl := r.stack
  rv_step text run [r.fine]
  rw [ite_eq_right (by decide)]
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8149992 x r.ptr r.size r.room [r.step]
  rv_step text 120 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, r.index, last_low r.left (Nat.succ_pos k)⟩,
    b.forget fun _ mem => .tail _ mem⟩

/-- The method builds the error in its frame and converts it. -/
theorem complains (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (run : Runs (here + 204) sp g s)
    (sub : ∀ q ∈ [(0, 8, link)], q ∈ l) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(128, 8, word 31), (120, 8, ptr), (112, 8, word 28), (0, 8, link)] 0 m ∧
      Enters btcdRV64ConvTTrampolineBase (here + 236) sp g m u ∧
      u.regs 10 = btcdRV64ScriptErrorTypeBase ∧ u.regs 11 = sp + word 112 := by
  have ex := code.1
  have k := (b.forget sub).kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  rv_put code k text 112 (word 28) rfl
  rv_step text run []
  rv_put code k text 120 _ rfl
  rv_step text run []
  rv_put code k text 128 (word 31) rfl
  rv_step text run []
  exact ⟨_, .refl, _, _, k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + 2381672#64 = btcdRV64ScriptErrorTypeBase by decide, rfl⟩

/-- The method returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 236) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧
      u.regs 10 = btcdRV64ErrorITabBase ∧ u.regs 11 = s.regs 10 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  refine ⟨k.get 80 4 (by decide) rfl (by decide) (by decide),
    k.get 84 4 (by decide) rfl (by decide) (by decide), k.load 144 (by decide) rfl, ?_⟩
  have table : here + (3146600 : Word) = btcdRV64ErrorITabBase := by decide
  rv_step text run [table, back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.Over
