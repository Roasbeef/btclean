import BtcLean.Impl.ISA.StackMoves
import BtcLean.Impl.ISA.StackWords
import BtcLean.Impl.ISA.RV64.MethodBody
import BtcLean.Impl.ISA.RV64.MethodBox
import BtcLean.Impl.ISA.RV64.MethodNeeds

/-!
  # The blocks of btcd's nipN on RV64

  nipN removes the item at an index. It checks the index against the length
  first, and it returns an error for an index outside the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64NipNBase

/-- The frame of the routine. It may spill two arguments. -/
abbrev layout : Layout := ⟨136, 16⟩

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g stk main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {l : Segwit.Fields} {i : Int} {s : State}

/-- The last index as the code computes it, also for an empty stack. -/
theorem last_index {n : Nat} (small : n < 2 ^ 31) :
    (((word n + -1).truncate 32).signExtend 64).toInt = (n : Int) - 1 := by
  have one : (word n + -1).truncate 32 = BitVec.ofInt 32 ((n : Int) - 1) := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast, word, BitVec.truncate,
      BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_ofNat_of_le (by decide)]
    rfl
  rw [BitVec.toInt_signExtend_of_le (by decide), one,
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- The index is outside the stack, or the routine goes on with it. -/
theorem check
    (b : StackStage p H layout rs sp g depth I start first stk main slots [] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs here (sp + word 136) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk)
    (index : ((s.regs 11).truncate 32).toInt = i) :
    CheckedArrives p s fun u => Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 u.mem ∧
      u.regs 10 = stk ∧ u.regs 11 = s.regs 11 ∧
      ((i < 0 ∨ (xs.length : Int) ≤ i) ∧ Runs (here + 62) sp g u ∨
        (0 ≤ i ∧ i < xs.length) ∧ Runs (here + 120) sp g u ∧ u.regs 12 = word xs.length) := by
  subst at_ index
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code k text run 136 128 back
  have b1 := b.turn k
  have n0 := b.holds.room
  have n1 := b.owned.small
  have int : (((s.regs 11).truncate 32).signExtend 64).toInt =
      ((s.regs 11).truncate 32).toInt := BitVec.toInt_signExtend_of_le (by decide)
  rv_step text run []
  refine ⟨⟨Nat.mod_one _, by simpa using b1.owned.fixed.1.1.field 0 1 (by decide)⟩, ?_⟩
  rw [int]
  by_cases low : ((s.regs 11).truncate 32).toInt < 0
  · rw [ite_eq_left (by simpa using low)]
    exact ⟨_, .refl, k, rfl, rfl, .inl ⟨.inl low, rfl, rfl, run.thread⟩⟩
  rw [ite_eq_right (by simpa using low)]
  rv_step text run [b1.holds.count]
  refine ⟨⟨lined_add b1.owned.lined.1 (by decide), b1.owned.count.read⟩, ?_⟩
  rw [last_index (by omega), int]
  by_cases high : ((s.regs 11).truncate 32).toInt ≤ (xs.length : Int) - 1
  · rw [ite_eq_left (by simpa using high)]
    exact ⟨_, .refl, k, rfl, rfl, .inr ⟨⟨by omega, by omega⟩, ⟨rfl, rfl, run.thread⟩, rfl⟩⟩
  rw [ite_eq_right (by simpa using high)]
  exact ⟨_, .refl, k, rfl, rfl, .inl ⟨.inr (by omega), rfl, rfl, run.thread⟩⟩

/-- The routine builds the error in its frame and converts it. -/
theorem complain (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs (here + 62) sp g s) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(128, 8, word 31), (120, 8, ptr), (112, 8, word 28), (0, 8, link)] 0 m ∧
      Enters btcdRV64ConvTTrampolineBase (here + 94) sp g m u ∧
      u.regs 10 = btcdRV64ScriptErrorTypeBase ∧ u.regs 11 = sp + word 112 := by
  have ex := code.1
  have k := b.kept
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
    show here + 2383928#64 = btcdRV64ScriptErrorTypeBase by decide, rfl⟩

/-- The routine returns the converted error. -/
theorem refuse (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 94) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧
      u.regs 13 = btcdRV64ErrorITabBase ∧ u.regs 14 = s.regs 10 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The registers after the routine has read the record at the index. There
are `n` items above it and `k` items below it. -/
structure Read (stk main : Word) (n k : Nat) (x : Item) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 10 = stk
  /-- The index. -/
  index : r 5 = word n
  /-- The number of items. -/
  count : r 12 = word (n + 1 + k)
  /-- The slot above the item and the slot of the item. -/
  slots : r 6 = word (k + 1) ∧ r 7 = word k
  /-- The offsets of these slots. -/
  offsets : r 8 = word (24 * (k + 1)) ∧ r 9 = word (24 * k)
  /-- The array. -/
  table : r 11 = main
  /-- The record of the item. -/
  item : r 16 = x.ptr ∧ r 17 = word x.bytes.length ∧ r 15 = word x.cap

/-- The code finds the record below the slot `k + 1`. -/
theorem below_slot (main : Word) (k : Nat) :
    word (24 * (k + 1)) + (-24 + main) = slot main k + word 0 ∧
    word (24 * (k + 1)) + (-24 + (main + 8)) = slot main k + word 8 ∧
    word (24 * (k + 1)) + (-24 + (main + 16)) = slot main k + word 16 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [slot, word, word, word]
    bv_omega

/-- The routine reads the record of the item. -/
theorem pick
    (b : StackStage p H layout rs sp g depth I start first stk main slots l cost
      (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs (here + 120) sp g s)
    (at_ : s.regs 10 = stk) (index : ((s.regs 11).truncate 32).toInt = hi.length)
    (size : s.regs 12 = word (hi ++ x :: lo).length) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 162) sp g u ∧
      Read stk main hi.length lo.length x u.regs := by
  subst at_
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have many : (hi ++ x :: lo).length = hi.length + 1 + lo.length := by simp; omega
  rw [many] at size
  have room := b.holds.room
  rw [many] at room
  have small := b.owned.small
  have above : word (hi.length + 1 + lo.length) - word hi.length = word (lo.length + 1) := by
    rw [Nat.add_assoc, count_sub, Nat.add_comm]
  have own : word (lo.length + 1) + -1 = word lo.length := by
    rw [word, word, BitVec.ofNat_add]; bv_omega
  have item : ScriptStack.Record s.mem (slot main lo.length) x := by
    simpa using (ScriptStack.rows_append.mp b.holds.rows).2.1
  have inside := (b.owned.slot (d := lo.length) (by omega)).read
  have lined := b.owned.even lo.length
  refine from_pc run.pc ?_
  rv_step text run [size, index_word index, above, own]
  have order : decide ((word (hi.length + 1 + lo.length)).toNat ≤ (word lo.length).toNat) =
      false := by
    refine decide_eq_false ?_
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [order, ite_eq_right (by decide)]
  have times : word (lo.length + 1) * 24 = word (24 * (lo.length + 1)) := by
    rw [Nat.mul_comm, word, word, BitVec.ofNat_mul]
    rfl
  have less : word (24 * (lo.length + 1)) + -24 = word (24 * lo.length) := by
    rw [word, word]; bv_omega
  rv_step text 162 run [b.holds.table, times, less, below_slot main]
  have read (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 24) :
      DataAccess p.readable (slot main lo.length + word off) 8 :=
    ⟨lined_add lined even, inside.field off 8 fits⟩
  exact ⟨⟨b.owned.lined.1, b.owned.fixed.1.1⟩, read 0 rfl (by decide), read 8 rfl (by decide),
    read 16 rfl (by decide), _, .refl, rfl, ⟨rfl, run.stack, run.thread⟩,
    ⟨rfl, rfl, size, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, item.1, item.2.1, item.2.2⟩⟩

/-- The routine returns the record that it saved in its frame. -/
theorem leave
    (b : Stage p H layout rs sp g depth I start first [(56, 8, word x.cap),
      (48, 8, word x.bytes.length), (88, 8, x.ptr), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 408) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧
      u.regs 10 = x.ptr ∧ u.regs 11 = word x.bytes.length ∧ u.regs 12 = word x.cap ∧
      u.regs 13 = 0 ∧ u.regs 14 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have w56 := rv_known% k 56 8 (word x.cap)
  have w48 := rv_known% k 48 8 (word x.bytes.length)
  have w88 := rv_known% k 88 8 x.ptr
  have ⟨back, read⟩ := k.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [w56, w48, w88, back, even]
  exact ⟨k.load 56 (by decide) rfl, k.load 88 (by decide) rfl, k.load 48 (by decide) rfl, read,
    ⟨rfl, rfl, run.thread⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩

/-- The index zero removes the top item. The routine only lowers the length. -/
theorem top
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(0, 8, link)] cost
      (x :: lo) s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 162) sp g s) (r : Read stk main 0 lo.length x s.regs) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧
      (u.regs 10 = x.ptr ∧ u.regs 11 = word x.bytes.length ∧ u.regs 12 = word x.cap ∧
      u.regs 13 = 0 ∧ u.regs 14 = 0) ∧
      StackStage p H layout rs sp g depth I start first stk main slots [(0, 8, link)] cost lo
        u.mem := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have less : word (0 + 1 + lo.length) + -1 = word lo.length := by
    rw [word, word]; bv_omega
  refine from_pc run.pc ?_
  rv_step text run [r.stack, r.index, r.count, less]
  rw [ite_eq_right (by decide)]
  rv_step text run [r.stack, r.index, r.count, less]
  refine (b.body.rest (hi := [x])).setCount code rfl rfl fun q next text => ?_
  have ⟨back, read⟩ := next.stage.kept.saved (link := link) (.head _)
  rv_step text run []
  rv_step text run [r.item.1, r.item.2.1, r.item.2.2, back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, by simp, next⟩

end BtcLean.Impl.ISA.RV64.Method.Nip
