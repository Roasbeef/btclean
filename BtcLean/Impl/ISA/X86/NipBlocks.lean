import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackMoves
import BtcLean.Impl.ISA.X86.GoBoxes
import BtcLean.Impl.ISA.X86.PopRun
import BtcLean.Impl.ISA.X86.StackBody

/-!
  # The blocks of btcd's nipN on x86-64

  nipN removes the item at an index. It checks the index against the length
  first, and it returns an error for an index outside the stack.
-/

namespace BtcLean.Impl.ISA.X86.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Pop (here layout)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g stk main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {l : Segwit.Fields} {i : Int} {s : State}

/-- The code raises the stack pointer by subtracting a negative number. -/
theorem up_frame (a : Word) : a - -128 = a + 128 := by bv_decide

/-- The last index as the code computes it, also for an empty stack. -/
theorem last_index {n : Nat} (small : n < 2 ^ 31) :
    ((((word n + -1).truncate 32).zeroExtend 64).truncate 32).toInt = (n : Int) - 1 := by
  have one : (((word n + -1).truncate 32).zeroExtend 64).truncate 32 =
      BitVec.ofInt 32 ((n : Int) - 1) := by
    rw [show ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x from fun x => by simp,
      Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast, word, BitVec.truncate,
      BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_ofNat_of_le (by decide)]
    rfl
  rw [one, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- The index is outside the stack, or the routine goes on with it. -/
theorem check
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(136, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (run : Runs here (sp + word 136) g s) (at_ : s.regs 0 = stk)
    (index : ((s.regs 3).truncate 32).toInt = i) :
    CheckedArrives p s fun u => Kept p H layout sp g depth I start s.mem [(136, 8, link)] 0 u.mem ∧
      u.regs 0 = stk ∧ u.regs 3 = s.regs 3 ∧
      ((i < 0 ∨ (xs.length : Int) ≤ i) ∧ Runs (here + 40) sp g u ∨
        (0 ≤ i ∧ i < xs.length) ∧ Runs (here + 110) sp g u ∧ u.regs 6 = word xs.length) := by
  subst at_ index
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 136 128 8 [(136, 8, link)]
  have b1 := b.turn k
  have n0 := b.holds.room
  have n1 := b.owned.small
  have base' : sp + (word 128 + -128) = sp := by simp [word]
  rw [base']
  refine ⟨by simpa using user.read (b1.owned.fixed.1.1.field 0 1 (by decide)), ?_⟩
  by_cases low : ((s.regs 3).truncate 32).toInt < 0
  · rw [ite_eq_left (by simpa using low)]
    exact ⟨by dsimp only; decide, _, .refl, k.forget (by simp), rfl, rfl,
      .inl ⟨.inl low, rfl, rfl, run.thread, run.low, run.high⟩⟩
  rw [ite_eq_right (by simpa using low)]
  go_step text 40 110 run [b1.holds.count]
  refine ⟨user.read b1.owned.count.read, ?_⟩
  rw [last_index (by omega)]
  by_cases high : ((s.regs 3).truncate 32).toInt ≤ (xs.length : Int) - 1
  · rw [ite_eq_left (by simpa using high)]
    exact ⟨by dsimp only; decide, _, .refl, k.forget (by simp), rfl, rfl,
      .inr ⟨⟨by omega, by omega⟩, ⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩⟩
  rw [ite_eq_right (by simpa using high)]
  exact ⟨by dsimp only; decide, _, .refl, k.forget (by simp), rfl, rfl,
    .inl ⟨.inr (by omega), rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- The routine builds the error in its frame and converts it. -/
theorem complain (b : Stage p H layout rs sp g depth I start first [(136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 40) sp g s) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(120, 8, word 31), (112, 8, ptr), (104, 8, word 28), (136, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 87) sp g m u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
      u.regs 3 = sp + word 104 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 104 8 (word 28) rfl
  go_step text run []
  go_put user code k text 112 8 (here + 3326870#64) rfl
  go_step text run []
  go_put user code k text 120 8 (word 31) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2781280#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The routine returns the converted error. -/
theorem refuse (b : Stage p H layout rs sp g depth I start first [(136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 87) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.mem = s.mem ∧
      u.regs 7 = btcdAMD64ErrorITabBase ∧ u.regs 6 = s.regs 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 136#64) 8 = link := k.holds (136, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [up_frame, BitVec.add_assoc, ret]
  exact ⟨k.get user 128 8 (by decide), k.get user 136 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

/-- The registers after the routine has read the record at the index. There
are `n` items above it and `k` items below it. -/
structure Read (stk main : Word) (n k : Nat) (x : Item) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 0 = stk
  /-- The capacity of the item. -/
  room : r 1 = word x.cap
  /-- The index. -/
  index : r 2 = word n
  /-- The number of items. -/
  count : r 3 = word (n + 1 + k)
  /-- The slot above the item. -/
  above : r 6 = word (k + 1)
  /-- The array. -/
  table : r 7 = main
  /-- The slot of the item. -/
  own : r 8 = word k
  /-- The slot above the item, in units of eight bytes. -/
  units : r 9 = word (3 * (k + 1))
  /-- The address of the item. -/
  item : r 10 = x.ptr
  /-- The length of the item. -/
  size : r 11 = word x.bytes.length

/-- An index as a 64-bit number. -/
theorem index_word {v : Word} {n : Nat} (index : (v.truncate 32).toInt = n) :
    (v.truncate 32).signExtend 64 = word n := by
  rw [BitVec.signExtend, index, word, BitVec.ofInt_natCast]

/-- The difference of two numbers of slots. -/
theorem count_sub (n k : Nat) : word (n + k) - word n = word k := by
  rw [word, word, word, BitVec.ofNat_add]; bv_omega

/-- The code multiplies a number of slots by three. -/
theorem triple (k : Nat) : word k + word k <<< 1 = word (3 * k) := by
  rw [word, word]
  bv_omega

/-- The code multiplies the size of a record in words by eight. -/
theorem octuple (k : Nat) : word k <<< 3 = word (8 * k) := by
  rw [word, word]
  bv_omega

/-- The code finds a record from the slot above it. -/
theorem below_slot (main : Word) (k : Nat) :
    main + (word (8 * (3 * (k + 1))) + -24) = slot main k + word 0 ∧
    main + (word (8 * (3 * (k + 1))) + -16) = slot main k + word 8 ∧
    main + (word (8 * (3 * (k + 1))) + -8) = slot main k + word 16 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [slot, word, word, word]
    bv_omega

/-- The routine reads the record of the item. -/
theorem pick
    (b : StackStage p H layout rs sp g depth I start first stk main slots l cost
      (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (run : Runs (here + 110) sp g s) (at_ : s.regs 0 = stk)
    (index : ((s.regs 3).truncate 32).toInt = hi.length)
    (size : s.regs 6 = word (hi ++ x :: lo).length) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 160) sp g u ∧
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
  refine from_pc run.pc ?_
  go_step text 160 run [size, index_word index, above, own]
  have order : (decide ((word (hi.length + 1 + lo.length)).toNat < (word lo.length).toNat) ||
      word (hi.length + 1 + lo.length) == word lo.length) = false := by
    rw [beq_eq_decide, ← Bool.decide_or]
    refine decide_eq_false ?_
    rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [order, ite_eq_right (by decide)]
  go_step text 160 run [b.holds.table, triple, octuple, below_slot main]
  exact ⟨user.read b.owned.fixed.1.1, user.read (inside.field 0 8 (by decide)),
    user.read (inside.field 8 8 (by decide)), user.read (inside.field 16 8 (by decide)),
    by dsimp only; decide, _, .refl, rfl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, item.2.2, rfl, rfl, rfl, rfl, rfl, rfl, 
      item.1, item.2.1⟩⟩

/-- The routine returns the record that it saved in its frame. -/
theorem leave
    (b : Stage p H layout rs sp g depth I start first [(48, 8, word x.cap),
      (40, 8, word x.bytes.length), (80, 8, x.ptr), (136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 529) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.mem = s.mem ∧ u.regs 0 = x.ptr ∧
      u.regs 3 = word x.bytes.length ∧ u.regs 1 = word x.cap ∧ u.regs 7 = 0 ∧ u.regs 6 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have w48 := known% k 48 8 (word x.cap)
  have w40 := known% k 40 8 (word x.bytes.length)
  have w80 := known% k 80 8 x.ptr
  have ret := known% k 136 8 link
  refine from_pc run.pc ?_
  go_step text run [w48, w40, w80, up_frame, BitVec.add_assoc, ret]
  exact ⟨k.get user 48 8 (by decide), k.get user 80 8 (by decide), k.get user 40 8 (by decide),
    k.get user 128 8 (by decide), k.get user 136 8 (by decide),
    by rwa [show readLE s.mem (sp + 136#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩

/-- The index zero removes the top item. The routine only lowers the length. -/
theorem top
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(136, 8, link)] cost
      (x :: lo) s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 160) sp g s)
    (r : Read stk main 0 lo.length x s.regs) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.regs 0 = x.ptr ∧
      u.regs 3 = word x.bytes.length ∧ u.regs 1 = word x.cap ∧ u.regs 7 = 0 ∧ u.regs 6 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots [(136, 8, link)] cost lo
        u.mem := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have less : word (0 + 1 + lo.length) + -1 = word lo.length := by
    rw [word, word]; bv_omega
  refine from_pc run.pc ?_
  go_step text run [r.stack, r.index, r.count, less]
  rw [show (!(word 0 == 0)) = false by decide, ite_eq_right (by decide)]
  go_step text run [r.stack, r.index, r.count, less]
  refine (b.body.rest (hi := [x])).setCount user code rfl rfl fun q next text => ?_
  have k := next.stage.kept
  have ret := known% k 136 8 link
  go_step text run []
  go_step text run [r.item, r.size, r.room, up_frame, BitVec.add_assoc, ret]
  exact ⟨k.get user 128 8 (by decide), k.get user 136 8 (by decide),
    by rwa [show readLE q (sp + 136#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, ⟨⟩, ⟨⟩, ⟨⟩, next⟩

end BtcLean.Impl.ISA.X86.Nip
