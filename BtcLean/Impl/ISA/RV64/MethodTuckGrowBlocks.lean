import BtcLean.Impl.ISA.RV64.MethodGrow
import BtcLean.Impl.ISA.RV64.MethodRow
import BtcLean.Impl.ISA.RV64.MethodTuckBlocks

/-!
  # Tuck with a full table on RV64

  Tuck first pops two items, so only its third push can find a full table. The
  blocks before and after the call of growslice are here.

  Checked claims:
  * The second push fills the table, and the method calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * Then it pushes the first item to the new table and returns nil.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (header_read)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g stk main new link : Word}
  {depth slots cost cap n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x y : Item} {rs : List (Word × Nat)} {s : State}

/-- The registers before the stores of the third push hold the first item, the depth and the
address of the table. -/
structure Last (stk main : Word) (x : Item) (n : Nat) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 5 = stk
  /-- The table, the depth and the size of a row. -/
  place : r 10 = main ∧ r 11 = word n ∧ r 8 = 24
  /-- The first item. -/
  first : r 16 = x.ptr ∧ r 7 = word x.bytes.length ∧ r 9 = word x.cap

/-- The method pushes the second item, which fills the table. So it asks growslice for a longer
one. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (quiet : Quiet p I start)
    (run : Runs (here + 222) sp g s) (r : Both stk x y s.regs) (full : xs.length + 1 = slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (y :: xs) m ∧
      Enters btcdRV64GrowSliceTrampolineBase (here + 404) sp g m u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  subst full
  obtain rfl := r.stack
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have free1 : xs.length < xs.length + 1 := Nat.lt_succ_self _
  refine from_pc run.pc ?_
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free1 main here 8208496 y r.second.1 r.second.2.1 r.second.2.2
    [r.step]
  have more : word (List.length (y :: xs)) + 1 = word (xs.length + 1 + 1) := by
    rw [List.length_cons, word, word, BitVec.ofNat_add (xs.length + 1)]
    rfl
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, more]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_right (full_array small)]
  rv_step text run []
  exact ⟨_, .refl, _, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 1904016#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call the method stores the new table in the header and loads the first item. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (saved link stk x) cost s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (quiet : Quiet p I start)
    (run : Runs (here + 404) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word n)
    (r12 : s.regs 12 = word cap) (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 s.mem)
    (lined : stk.toNat % 8 = 0) (mine : (stk, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 450) sp g u ∧ Last stk new x n u.regs ∧
      Stage p H layout rs sp g depth I start first (saved link stk x) cost u.mem ∧
      GoSpent H sp [(stk, 24)] 0 s.mem u.mem ∧
      readLE u.mem stk 8 = new ∧ readLE u.mem (stk + 16) 8 = word cap ∧
        readLE u.mem (stk + 8) 8 = readLE s.mem (stk + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cover : ∃ r ∈ rs, Inside (stk, 24) r := ⟨_, mine, .refl _⟩
  rv_step text run [rv_known% h 136 8 stk, r12]
  refine ⟨h.load 136 (by decide) rfl, ?_⟩
  refine b.poke code header cover 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8208496 = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [flag, Quiet.now quiet b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) cover 0 (BitVec.add_zero _).symm (by decide) lined
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  rv_step text 450 run [rv_known% h 88 8 (word x.bytes.length), rv_known% h 104 8 (word x.cap),
    rv_known% h 120 8 x.ptr]
  refine ⟨h.load 88 (by decide) rfl, h.load 104 (by decide) rfl, h.load 120 (by decide) rfl, ?_⟩
  subst eq1 eq2
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, ⟨r10, r11, rfl⟩, rfl, rfl, rfl⟩, b,
    e1.trans e2, header_read _ _ _ _⟩

/-- The method pushes the first item again to a table with room and returns nil. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x)
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 450) sp g s)
    (r : Last stk main x (xs.length + 1) s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 10 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x)
        cost (x :: xs) u.mem := by
  obtain ⟨eng, ⟨r10, r11, r8⟩, ptr, size, room⟩ := r
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_row code quiet text run b free main here 8208496 x ptr size room [r10, r11, r8, eng]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, b⟩

end BtcLean.Impl.ISA.RV64.Method.Tuck
