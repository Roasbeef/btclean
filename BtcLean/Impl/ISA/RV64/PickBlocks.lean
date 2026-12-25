import BtcLean.Impl.ISA.LoopPick
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of OP_PICK on RV64

  The function pops the index with PopInt and limits it to 32 bits. The compiler
  put the code of the read, of the push and of the error into the function.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Pick

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64OpPickBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨128, 40⟩

/-- The words that the function keeps: the engine and the return address. -/
abbrev kept (link vm : Word) : Segwit.Fields := [(168, 8, vm), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word} {n : Int}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs hi lo : List Item} {x : Item} {s : State}

/-- The function opens its frame and calls PopInt. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (run : Runs here (sp + word 128) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (kept link vm) 0 m ∧
      Enters btcdRV64StackPopIntBase (here + 58) sp g m u ∧ u.regs 10 = vm + 288 := by
  subst at_
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 128 128 back
  rv_step text run []
  rv_put code h text 168 (s.regs 14) rfl
  rv_step text run []
  refine ⟨⟨by omega, by simpa using read⟩, ?_⟩
  exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- The function returns the error of PopInt. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 58) sp g s) (bad : s.regs 11 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 11 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_left (by simpa using bad)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The function compares the index with the length of the stack. -/
theorem finds
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (run : Runs (here + 58) sp g s)
    (value : s.regs 10 = BitVec.ofInt 64 n) (nil : s.regs 11 = 0) (small : n.natAbs < 2 ^ 31) :
    CheckedArrives p s fun u => u.mem = s.mem ∧
      ((n < 0 ∨ (xs.length : Int) ≤ n) ∧ Runs (here + 116) sp g u ∨
        (0 ≤ n ∧ n < xs.length) ∧ Runs (here + 172) sp g u ∧ u.regs 6 = vm ∧
          u.regs 7 = word xs.length ∧ u.regs 10 = BitVec.ofInt 64 n) := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w168 := rv_known% h 168 8 vm
  refine from_pc run.pc ?_
  rv_step text run [nil]
  rw [ite_eq_right (by decide)]
  rv_step text run [value]
  have same : (BitVec.ofInt 64 n).toInt = n := BitVec.toInt_ofInt_eq_self (by decide)
    (by omega) (by omega)
  rw [ite_eq_left (decide_eq_true (by
    rw [same]
    refine (show n ≤ 2147483647 by omega).trans_eq ?_
    decide))]
  rv_step text run []
  rw [ite_eq_left (decide_eq_true (by
    rw [value, same]
    refine Eq.trans_le ?_ (show -2147483648 ≤ n by omega)
    decide))]
  rv_step text run [value, Loop.wide_index small, same]
  by_cases low : n < 0
  · rw [ite_eq_left (by simpa using low)]
    exact ⟨_, .refl, rfl, .inl ⟨.inl low, rfl, run.stack, run.thread⟩⟩
  rw [ite_eq_right (by simpa using low)]
  have fit := b.owned.small
  have few := b.holds.room
  have count := b.holds.count
  have load8 := b.loads.1
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  rw [e8] at load8 count
  have len : (word xs.length).truncate 32 = BitVec.ofNat 32 xs.length := by simp [word]
  rv_step text run [w168, count, same, len,
    count_wide (show xs.length < 2 ^ 31 by omega)]
  refine ⟨h.load 168 (by decide) rfl, load8, ?_⟩
  rw [word_int (by omega)]
  by_cases short : (xs.length : Int) ≤ n
  · rw [ite_eq_right (by simpa using short)]
    exact ⟨_, .refl, rfl, .inl ⟨.inr short, rfl, run.stack, run.thread⟩⟩
  rw [ite_eq_left (by simpa using short)]
  exact ⟨_, .refl, rfl, .inr ⟨by omega, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, value⟩⟩

/-- The function reads the record of the item. -/
theorem reads
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
      cost (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (run : Runs (here + 172) sp g s)
    (r6 : s.regs 6 = vm) (r7 : s.regs 7 = word (hi ++ x :: lo).length)
    (index : s.regs 10 = word hi.length) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 218) sp g u ∧ u.regs 6 = vm ∧
      u.regs 8 = 24 ∧ u.regs 7 = x.ptr ∧ u.regs 9 = word x.bytes.length ∧
      u.regs 5 = word x.cap ∧ u.regs 10 = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have few := b.holds.room
  have fit := b.owned.small
  have ⟨above, own, order, item⟩ := b.above
  rw [List.length_append, List.length_cons] at few
  refine from_pc run.pc ?_
  have low : (word hi.length).truncate 32 = BitVec.ofNat 32 hi.length := by simp [word]
  rv_step text run [r6, r7, index, low, count_wide (show hi.length < 2 ^ 31 by omega), above,
    own]
  rw [order, ite_eq_right (by decide)]
  rv_step text 218 run [r6, b.holds.table, times_24, by_24, Nip.below_slot main]
  have inside := (b.owned.slot (d := lo.length) (by omega)).read
  have lined := b.owned.even lo.length
  have read (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 24) :
      DataAccess p.readable (slot main lo.length + word off) 8 :=
    ⟨lined_add lined even, inside.field off 8 fits⟩
  exact ⟨b.loads.2.1, read 0 rfl (by decide), read 8 rfl (by decide), read 16 rfl (by decide), _,
    .refl, rfl, ⟨rfl, run.stack, run.thread⟩, r6, rfl, item.1, item.2.1, item.2.2, rfl⟩

/-- The function pushes the copy and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 218) sp g s) (r6 : s.regs 6 = vm)
    (r8 : s.regs 8 = 24) (ptr : s.regs 7 = x.ptr) (size : s.regs 9 = word x.bytes.length)
    (room : s.regs 5 = word x.cap) (nil : s.regs 10 = 0) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 10 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
        cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  have e16 : vm + 288 + 16 = vm + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [nil]
  rw [ite_eq_right (by decide)]
  rv_step text run [r6, limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8191432 x ptr size room [e8, r8]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, b⟩

/-- The function builds the error in its frame and converts it. -/
theorem complains (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (run : Runs (here + 116) sp g s) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(120, 8, word 31), (112, 8, ptr), (104, 8, word 28), (0, 8, link)] 0 m ∧
      Enters btcdRV64ConvTTrampolineBase (here + 148) sp g m u ∧
      u.regs 10 = btcdRV64ScriptErrorTypeBase ∧ u.regs 11 = sp + word 104 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  rv_put code k text 104 (word 28) rfl
  rv_step text run []
  rv_put code k text 112 _ rfl
  rv_step text run []
  rv_put code k text 120 (word 31) rfl
  rv_step text run []
  exact ⟨_, .refl, _, _, k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + 2422246#64 + 866#64 = btcdRV64ScriptErrorTypeBase by decide, rfl⟩

/-- The function returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpPick)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 148) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 10 = btcdRV64ErrorITabBase ∧ u.regs 11 = s.regs 10 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  refine ⟨k.load 168 (by decide) rfl, ?_⟩
  have table : here + (3188040 : Word) = btcdRV64ErrorITabBase := by decide
  rv_step text run [table]
  rv_step text run [back, even, table]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.Pick
