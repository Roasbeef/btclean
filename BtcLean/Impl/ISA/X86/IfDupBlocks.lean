import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.BoolBlocks
import BtcLean.Impl.ISA.X86.IfDupLoaded
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of OP_IFDUP on x86-64

  The function reads the record of the top item, finds the value of its bytes,
  and pushes a copy of the record if the value is not zero. The compiler put the
  code of all three steps into the function.
-/

namespace BtcLean.Impl.ISA.X86.IfDup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.Btcd.RiscV (readByte)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpIfDupBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨120, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word}
  {depth slots cost i : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs : List Item} {x : Item} {s : State} {b : UInt8} {bytes : List UInt8}

/-- The function reads the record of the top item and starts at its first byte. -/
theorem reads
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(120, 8, link)]
      cost (x :: xs) s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (run : Runs here (sp + word 120) g s) (at_ : s.regs 6 = vm) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start s.mem [(120, 8, link)] 0 u.mem ∧
      Runs (here + 181) sp g u ∧ Loaded vm x u.regs ∧ u.regs 0 = word 0 := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have fit := b.owned.small
  have few := b.holds.room
  go_open user code h text run 120 112 [(120, 8, link)]
  go_put user code h text 160 8 (s.regs 6) rfl
  replace h := h.forget (l' := [(120, 8, link)]) (by simp)
  replace b := b.turn h
  have count := b.holds.count
  have ⟨_, load8, load0⟩ := b.loads user
  have e8 : s.regs 6 + 288 + 8 = s.regs 6 + 296 := by bv_decide
  rw [e8] at load8 count
  rw [List.length_cons] at few count
  have ⟨_, own, order, item⟩ := b.above (hi := [])
  have low : (word (xs.length + 1)).truncate 32 = BitVec.ofNat 32 (xs.length + 1) := by
    simp [word]
  rw [List.nil_append, List.length_cons] at order
  go_step text 160 181 run []
  refine ⟨load8, ?_⟩
  rw [count, low, count_int (by omega), ite_eq_right (by simp)]
  go_step text 160 181 run [own]
  rw [order, ite_eq_right (by decide)]
  have ⟨s0, s8, s16⟩ := Nip.below_slot main xs.length
  go_step text 160 181 run [b.holds.table, Nip.triple, Nip.octuple, s0, s8, s16]
  have ptr := item.1
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at ptr
  have inside := (b.owned.slot (d := xs.length) (by omega)).read
  refine ⟨load0, user.read (inside.field 0 8 (by decide)), user.read (inside.field 8 8 (by decide)),
    user.read (inside.field 16 8 (by decide)), ?_⟩
  go_step text 160 181 run []
  go_step text 181 run []
  exact ⟨by dsimp only; decide, _, .refl, h, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    ⟨ptr, item.2.1, item.2.2, rfl⟩, rfl⟩

/-- The stack is empty, so the function builds the error in its frame and
converts it. -/
theorem complains
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(120, 8, link)]
      cost [] s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 120) g s) (at_ : s.regs 6 = vm) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(104, 8, word 31), (96, 8, ptr), (88, 8, word 28), (120, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 133) sp g m u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
      u.regs 3 = sp + word 88 := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 120 112 [(120, 8, link)]
  go_put user code h text 160 8 (s.regs 6) rfl
  replace h := h.forget (l' := [(120, 8, link)]) (by simp)
  replace b := b.turn h
  have count := b.holds.count
  have ⟨_, load8, _⟩ := b.loads user
  have e8 : s.regs 6 + 288 + 8 = s.regs 6 + 296 := by bv_decide
  rw [e8] at load8 count
  go_step text run []
  refine ⟨load8, ?_⟩
  rw [count, ite_eq_left (by decide)]
  go_step text run []
  go_put user code h text 88 8 (word 28) rfl
  go_step text run []
  go_put user code h text 96 8 _ rfl
  go_step text run []
  go_put user code h text 104 8 (word 31) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2829376#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The function returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 133) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 0 = btcdAMD64ErrorITabBase := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 120 8 link
  have table : here + (3593312 : Word) = btcdAMD64ErrorITabBase := by decide
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨k.get user 160 8 (by decide), ?_⟩
  go_step text run [table, ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE s.mem (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- All bytes are zero. -/
theorem stops (k : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (run : Runs (here + 181) sp g s)
    (r : Loaded vm x s.regs) (index : s.regs 0 = word x.bytes.length) :
    CheckedArrives p s fun u => Runs (here + 401) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now k.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 181 run [r.size, index]
  rw [ite_eq_left (by simp)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- The function looks at one byte. It goes on after a zero, and otherwise it
knows the value of the item. -/
theorem looks (k : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (run : Runs (here + 181) sp g s)
    (r : Loaded vm x s.regs) (index : s.regs 0 = word i) (small : x.bytes.length < 2 ^ 63)
    (more : i + (bytes.length + 1) = x.bytes.length) (read : Span p.readable x.ptr x.bytes.length)
    (byte : s.mem (x.ptr + word i) = b.toBitVec) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Loaded vm x u.regs ∧
      (b = 0 ∧ Runs (here + 181) sp g u ∧ u.regs 0 = word (i + 1) ∨
        b ≠ 0 ∧ Runs (here + if castToBool (b :: bytes) then 219 else 401) sp g u) := by
  have ex := code.1
  have text := code.now k.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 181 run [r.size, r.ptr, index]
  have less : ¬(word x.bytes.length).toInt ≤ (word i).toInt := by
    rw [word_int small, word_int (by omega)]
    omega
  rw [ite_eq_right (by simpa using less)]
  go_step text 181 run [r.size, r.ptr, index]
  have value : readLE s.mem (x.ptr + word i) 1 = b.toBitVec.zeroExtend 64 := by rw [readByte, byte]
  refine ⟨user.read (read.field i 1 (by omega)), ?_⟩
  rw [value, PopBool.test_byte]
  have hold {r' : Nat → Word} (h2 : r' 2 = s.regs 2) (h6 : r' 6 = s.regs 6)
      (h9 : r' 9 = s.regs 9) (h10 : r' 10 = s.regs 10) : Loaded vm x r' :=
    ⟨h9.trans r.ptr, h10.trans r.size, h2.trans r.room, h6.trans r.engine⟩
  by_cases zero : b = 0
  · rw [ite_eq_left (by simpa using zero)]
    go_step text 181 run [index]
    exact ⟨by dsimp only; decide, _, .refl, rfl, hold rfl rfl rfl rfl, .inl ⟨zero,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩, PopBool.count_up i⟩⟩
  rw [ite_eq_right (by simpa using zero)]
  go_step text 219 401 run [r.size, index]
  have last : (!word i == word x.bytes.length + -1) = !decide (bytes = []) := by
    rw [← more, Bool.not_inj_iff, beq_eq_decide]
    refine decide_eq_decide.mpr ?_
    rw [← List.length_eq_zero_iff, ← BitVec.toNat_inj, word, word]
    bv_omega
  rw [last]
  by_cases tail : bytes = []
  · subst tail
    rw [ite_eq_right (by simp)]
    go_step text 219 401 run [index]
    rw [show (b.toBitVec.zeroExtend 64 <<< 56 == (-128 : BitVec 8).zeroExtend 64 <<< 56) =
      !castToBool [b] by rw [← PopBool.last_byte zero, Bool.not_not]]
    by_cases value : castToBool [b]
    · rw [ite_eq_right (by simp [value]), ite_eq_left value]
      exact ⟨by dsimp only; decide, _, .refl, rfl, hold rfl rfl rfl rfl, .inr ⟨zero, rfl, run.stack,
        run.thread, run.low, run.high⟩⟩
    rw [ite_eq_left (by simp [value]), ite_eq_right value]
    exact ⟨by dsimp only; decide, _, .refl, rfl, hold rfl rfl rfl rfl, .inr ⟨zero, rfl, run.stack,
      run.thread, run.low, run.high⟩⟩
  rw [ite_eq_left (by simpa using tail), ite_eq_left (by simp [castToBool, zero, tail])]
  exact ⟨by dsimp only; decide, _, .refl, rfl, hold rfl rfl rfl rfl, .inr ⟨zero, rfl, run.stack,
    run.thread, run.low, run.high⟩⟩

/-- The value of the item is zero, and the function returns nil. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 401) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧ u.regs 0 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 120 8 link
  refine from_pc run.pc ?_
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE s.mem (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The value of the item is not zero. The function pushes the copy and returns
nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(120, 8, link)]
      cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 219) sp g s) (r : Loaded vm x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 0 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(120, 8, link)]
        cost (x :: xs) u.mem := by
  obtain ⟨ptr, size, room, rfl⟩ := r
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 6 + 288 + 8 = s.regs 6 + 296 := by bv_decide
  have e16 : s.regs 6 + 288 + 16 = s.regs 6 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8674416 x ptr size room
  have k := b.stage.kept
  have ret := known% k 120 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE _ (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.IfDup
