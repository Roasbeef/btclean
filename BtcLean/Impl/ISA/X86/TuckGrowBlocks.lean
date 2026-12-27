import BtcLean.Impl.ISA.X86.PayToHashSetFull
import BtcLean.Impl.ISA.X86.StackGrow
import BtcLean.Impl.ISA.X86.StackRow
import BtcLean.Impl.ISA.X86.TuckBlocks

/-!
  # Tuck with a full table on x86-64

  Tuck first pops two items, so only its third push can find a full table. The
  blocks before and after the call of growslice are here.

  Checked claims:
  * The second push fills the table, and the method calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * Then it pushes the first item to the new table and returns nil.
-/

namespace BtcLean.Impl.ISA.X86.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
  stack : r 2 = stk
  /-- The table and the depth. -/
  place : r 0 = main ∧ r 3 = word n
  /-- The first item. -/
  first : r 13 = x.ptr ∧ r 9 = word x.bytes.length ∧ r 6 = word x.cap

/-- The method pushes the second item, which fills the table. So it asks growslice for a longer
one. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p)
    (quiet : Quiet p I start) (deep : 8 ≤ depth) (run : Runs (here + 298) sp g s)
    (r : Both stk x y s.regs) (full : xs.length + 1 = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (y :: xs) m ∧
      Enters btcdAMD64GrowSliceBase (here + 510) sp g m u ∧ u.regs 0 = main ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  subst full
  obtain rfl := r.stack
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have free1 : xs.length < xs.length + 1 := Nat.lt_succ_self _
  refine from_pc run.pc ?_
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free1 here 8625712 y r.second.1 r.second.2.1 r.second.2.2
  have more : word (List.length (y :: xs)) + 1 = word (xs.length + 1 + 1) := by
    rw [List.length_cons, word, word, BitVec.ofNat_add (xs.length + 1)]
    rfl
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, more]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_right (by simpa using PayToHash.Set.full_table small)]
  go_step text run []
  have h := b.stage.kept
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2242624#64 = GoElement.bytes.base by decide⟩

/-- After the call the method stores the new table in the header and loads the first item. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (saved link stk x) cost s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 510) sp g s) (r0 : s.regs 0 = new)
    (r3 : s.regs 3 = word n) (r1 : s.regs 1 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 s.mem) (mine : (stk, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 564) sp g u ∧ Last stk new x n u.regs ∧
      Stage p H layout rs sp g depth I start first (saved link stk x) cost u.mem ∧
      GoEffect p writerAssert H sp [(stk, 24)] 0 s.mem u.mem ∧
      readLE u.mem stk 8 = new ∧ readLE u.mem (stk + 16) 8 = word cap ∧
        readLE u.mem (stk + 8) 8 = readLE s.mem (stk + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 128 8 stk, r1]
  refine ⟨h.get user 128 8 (by decide), ?_⟩
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8625712 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, Quiet.now quiet b.kept.frame, ite_eq_left (by decide)]
  refine ⟨Canonical.read user (by
    simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  go_step text 564 run [known% h 88 8 (word x.cap), known% h 72 8 (word x.bytes.length),
    known% h 104 8 x.ptr]
  refine ⟨h.get user 88 8 (by decide), h.get user 72 8 (by decide), h.get user 104 8 (by decide),
    ?_⟩
  subst eq1 eq2
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, ⟨r0, r3⟩, ⟨rfl, rfl, rfl⟩⟩, b, e1.trans e2, header_read _ _ _ _⟩

/-- The method pushes the first item again to a table with room and returns nil. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x)
      cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 564) sp g s) (r : Last stk main x (xs.length + 1) s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 0 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x)
        cost (x :: xs) u.mem := by
  obtain ⟨eng, ⟨r0, r3⟩, ptr, size, room⟩ := r
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_row user code quiet text run b free here 8625712 x ptr size room [r0, r3, eng]
  have k := b.stage.kept
  have ret := known% k 120 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE _ (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.Tuck
