import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of OP_IFDUP on RV64

  The function looks at the bytes of the top item and pushes a copy of the item
  if its value is not zero. The compiler put the code of the read, of the test,
  of the push and of the error into the function.
-/

namespace BtcLean.Impl.ISA.RV64.Method.IfDup

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64OpIfDupBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨128, 40⟩

/-- The registers hold the item, the engine and the size of a record. -/
structure Loaded (vm : Word) (x : Item) (r : Nat → Word) : Prop where
  /-- The address of the item. -/
  ptr : r 6 = x.ptr
  /-- Its length. -/
  size : r 8 = word x.bytes.length
  /-- Its capacity. -/
  room : r 5 = word x.cap
  /-- The size of a record. -/
  record : r 7 = 24
  /-- The engine. -/
  engine : r 14 = vm

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word}
  {depth slots cost i : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs : List Item} {x : Item} {s : State} {b : UInt8} {bytes : List UInt8}

/-- The function reads the record of the top item and starts at its first byte. -/
theorem reads
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [] cost (x :: xs)
      s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (run : Runs here (sp + word 128) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 u.mem ∧
      Runs (here + 176) sp g u ∧ Loaded vm x u.regs ∧ u.regs 9 = word 0 := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 128 128 back
  rv_step text run []
  rv_put code h text 168 (s.regs 14) rfl
  replace h := h.forget (l' := [(0, 8, link)]) (by simp)
  have b := b.turn h
  have fit := b.owned.small
  have few := b.holds.room
  have count := b.holds.count
  have ⟨load8, load0, _⟩ := b.loads
  have e8 : s.regs 14 + 288 + 8 = s.regs 14 + 296 := by bv_decide
  rw [e8] at load8 count
  rw [List.length_cons] at few
  have ⟨_, own, order, item⟩ := b.above (hi := [])
  have low : (word (xs.length + 1)).truncate 32 = BitVec.ofNat 32 (xs.length + 1) := by
    simp [word]
  rw [List.nil_append, List.length_cons] at order
  rv_step text run [count, List.length_cons, low, count_wide (show xs.length + 1 < 2 ^ 31 by omega)]
  refine ⟨load8, ?_⟩
  rw [word_int (by omega), ite_eq_right (by simp)]
  rv_step text run [own]
  rw [order, ite_eq_right (by decide)]
  rv_step text 176 run [b.holds.table, times_24, by_24, Nip.below_slot main]
  have inside := (b.owned.slot (d := xs.length) (by omega)).read
  have lined := b.owned.even xs.length
  have read (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 24) :
      DataAccess p.readable (slot main xs.length + word off) 8 :=
    ⟨lined_add lined even, inside.field off 8 fits⟩
  refine ⟨load0, read 0 rfl (by decide), read 8 rfl (by decide), read 16 rfl (by decide), ?_⟩
  rv_step text 176 run []
  rv_step text 176 run []
  exact ⟨_, .refl, h, ⟨rfl, rfl, run.thread⟩, ⟨item.1, item.2.1, item.2.2, rfl, rfl⟩, rfl⟩

/-- The stack is empty, so the function builds the error in its frame and
converts it. -/
theorem complains
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [] cost []
      s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (run : Runs here (sp + word 128) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(120, 8, word 31), (112, 8, ptr), (104, 8, word 28), (0, 8, link)] 0 m ∧
      Enters btcdRV64ConvTTrampolineBase (here + 132) sp g m u ∧
      u.regs 10 = btcdRV64ScriptErrorTypeBase ∧ u.regs 11 = sp + word 104 := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 128 128 back
  rv_step text run []
  rv_put code h text 168 (s.regs 14) rfl
  replace h := h.forget (l' := [(0, 8, link)]) (by simp)
  have b := b.turn h
  have count := b.holds.count
  have ⟨load8, _, _⟩ := b.loads
  have e8 : s.regs 14 + 288 + 8 = s.regs 14 + 296 := by bv_decide
  rw [e8] at load8 count
  rv_step text run [count, List.length_nil]
  refine ⟨load8, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_step text run []
  rv_put code h text 104 (word 28) rfl
  rv_step text run []
  rv_put code h text 112 _ rfl
  rv_step text run []
  rv_put code h text 120 (word 31) rfl
  rv_step text run []
  exact ⟨_, .refl, _, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩,
    show here + 2423480#64 = btcdRV64ScriptErrorTypeBase by decide, rfl⟩

/-- The function returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 132) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 10 = btcdRV64ErrorITabBase := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  refine ⟨k.load 168 (by decide) rfl, ?_⟩
  have table : here + (3188408 : Word) = btcdRV64ErrorITabBase := by decide
  rv_step text run [table, back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- All bytes are zero. -/
theorem stops (k : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (run : Runs (here + 176) sp g s)
    (r : Loaded vm x s.regs) (index : s.regs 9 = word x.bytes.length) :
    CheckedArrives p s fun u => Runs (here + 350) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now k.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 176 run [r.size, index]
  rw [ite_eq_left (by simp)]
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, rfl⟩

/-- The test of a byte. -/
theorem byte_zero (b : UInt8) : (b.toBitVec.zeroExtend 64 == (0 : Word)) = (b == 0) := by
  obtain ⟨b⟩ := b
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]
  change _ ↔ b = 0#8
  constructor <;> intro h
  · bv_decide
  subst h
  rfl

/-- The test of the last byte. Only the sign bit means zero. -/
theorem byte_sign (some' : b ≠ 0) :
    (b.toBitVec.zeroExtend 64 == (128 : Word)) = !castToBool [b] := by
  have test : (b.toBitVec.zeroExtend 64 == (128 : Word)) = (b == 0x80) := by
    obtain ⟨b⟩ := b
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]
    change _ ↔ b = 128#8
    constructor <;> intro h
    · bv_decide
    subst h
    rfl
  rw [test, beq_eq_decide]
  simp [castToBool, some']

/-- The function looks at one byte. It goes on after a zero, and otherwise it
knows the value of the item. -/
theorem looks (k : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (run : Runs (here + 176) sp g s)
    (r : Loaded vm x s.regs) (index : s.regs 9 = word i) (small : x.bytes.length < 2 ^ 63)
    (more : i + (bytes.length + 1) = x.bytes.length) (read : Span p.readable x.ptr x.bytes.length)
    (byte : s.mem (x.ptr + word i) = b.toBitVec) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Loaded vm x u.regs ∧
      (b = 0 ∧ Runs (here + 176) sp g u ∧ u.regs 9 = word (i + 1) ∨
        b ≠ 0 ∧ Runs (here + if castToBool (b :: bytes) then 208 else 350) sp g u) := by
  have ex := code.1
  have text := code.now k.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 176 run [r.size, r.ptr, index]
  have less : ¬(word x.bytes.length).toInt ≤ (word i).toInt := by
    rw [word_int small, word_int (by omega)]
    omega
  rw [ite_eq_right (by simpa using less)]
  rv_step text 176 run [r.size, r.ptr, index]
  have value : readLE s.mem (x.ptr + word i) 1 = b.toBitVec.zeroExtend 64 := by rw [readByte, byte]
  refine ⟨⟨by omega, read.field i 1 (by omega)⟩, ?_⟩
  rw [value]
  by_cases zero : b = 0
  · subst zero
    rw [ite_eq_left (by decide)]
    rv_step text 176 run [index]
    exact ⟨_, .refl, rfl, ⟨r.ptr, r.size, r.room, r.record, r.engine⟩,
      .inl ⟨⟨rfl, run.stack, run.thread⟩, (BitVec.ofNat_add i 1).symm⟩⟩
  rw [byte_zero, ite_eq_right (by simpa using zero)]
  rv_step text 176 run [r.size, index]
  have last : (word i != word x.bytes.length + -1) = !decide (bytes = []) := by
    rw [← more, bne, Bool.not_inj_iff, beq_eq_decide]
    refine decide_eq_decide.mpr ?_
    rw [← List.length_eq_zero_iff, ← BitVec.toNat_inj, word, word]
    bv_omega
  rw [last]
  by_cases tail : bytes = []
  · subst tail
    rw [ite_eq_right (by simp)]
    rv_step text 176 run []
    rw [byte_sign zero]
    by_cases value : castToBool [b]
    · rw [ite_eq_right (by simp [value]), ite_eq_left value]
      exact ⟨_, .refl, rfl, ⟨r.ptr, r.size, r.room, r.record, r.engine⟩, .inr ⟨zero, rfl,
        run.stack, run.thread⟩⟩
    rw [ite_eq_left (by simp [value]), ite_eq_right value]
    exact ⟨_, .refl, rfl, ⟨r.ptr, r.size, r.room, r.record, r.engine⟩, .inr ⟨zero, rfl,
      run.stack, run.thread⟩⟩
  rw [ite_eq_left (by simpa using tail), ite_eq_left (by simp [castToBool, zero, tail])]
  exact ⟨_, .refl, rfl, ⟨r.ptr, r.size, r.room, r.record, r.engine⟩, .inr ⟨zero, rfl,
    run.stack, run.thread⟩⟩

/-- The value of the item is zero, and the function returns nil. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 350) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 10 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The value of the item is not zero. The function pushes the copy and returns
nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(0, 8, link)]
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 208) sp g s) (r : Loaded vm x s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 10 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(0, 8, link)]
        cost (x :: xs) u.mem := by
  obtain ⟨ptr, size, room, record, rfl⟩ := r
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 14 + 288 + 8 = s.regs 14 + 296 := by bv_decide
  have e16 : s.regs 14 + 288 + 16 = s.regs 14 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8191800 x ptr size room [e8, record]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, b⟩

end BtcLean.Impl.ISA.RV64.Method.IfDup
