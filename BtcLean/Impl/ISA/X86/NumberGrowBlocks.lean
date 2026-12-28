import BtcLean.Impl.ISA.X86.NumberPushCode
import BtcLean.Impl.ISA.X86.PayToHashSetFull
import BtcLean.Impl.ISA.X86.StackGrow
import BtcLean.Impl.ISA.X86.StackRow

/-!
  # PushInt with a full table on x86-64

  If the table is full, PushInt calls growslice before it pushes the bytes of
  the number. The blocks before the call and after it are here.

  Checked claims:
  * PushInt keeps the record of the bytes in its frame and calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * Then it pushes the bytes to the new table and returns.
-/

namespace BtcLean.Impl.ISA.X86.NumberPush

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
  {rs : List (Word × Nat)} {x : Item} {s : State}

/-- The registers before the push hold the address, the length and the capacity of the bytes. -/
def Bytes (x : Item) (r : Nat → Word) : Prop :=
  r 1 = x.ptr ∧ r 2 = word x.bytes.length ∧ r 3 = word x.cap

/-- The words of the frame during the call of growslice. -/
abbrev spilled (link stk : Word) (x : Item) : Segwit.Fields :=
  [(80, 8, word x.cap), (96, 8, x.ptr), (72, 8, word x.bytes.length), (120, 8, stk), (112, 8, link)]

/-- With a full table PushInt asks growslice for a longer one. -/
theorem grows
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(120, 8, stk), (112, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 97) sp g s) (at_ : s.regs 0 = stk) (r : Bytes x s.regs)
    (full : xs.length = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled link stk x) 0 m ∧
      Enters btcdAMD64GrowSliceBase (here + 157) sp g m u ∧ u.regs 0 = main ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  subst full at_
  obtain ⟨ptr, size, room⟩ := r
  have ex := code.1
  have h := b.stage.kept.rebase
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_right (by simpa using PayToHash.Set.full_table small)]
  go_step text run [size]
  go_put user code h text 72 8 (word x.bytes.length) rfl
  go_step text run [ptr]
  go_put user code h text 96 8 x.ptr rfl
  go_step text run [room]
  go_put user code h text 80 8 (word x.cap) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2282400#64 = GoElement.bytes.base by decide⟩

/-- After the call PushInt stores the new table in the header and loads the record again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled link stk x) cost s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 157) sp g s) (r0 : s.regs 0 = new)
    (r3 : s.regs 3 = word n) (r1 : s.regs 1 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 s.mem) (mine : (stk, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 217) sp g u ∧
      (u.regs 0 = stk ∧ u.regs 9 = word n ∧ u.regs 10 = new) ∧ Bytes x u.regs ∧
      Stage p H layout rs sp g depth I start first (spilled link stk x) cost u.mem ∧
      GoEffect p writerAssert H sp [(stk, 24)] 0 s.mem u.mem ∧
      readLE u.mem stk 8 = new ∧ readLE u.mem (stk + 16) 8 = word cap ∧
        readLE u.mem (stk + 8) 8 = readLE s.mem (stk + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 120 8 stk, r1]
  refine ⟨h.get user 120 8 (by decide), ?_⟩
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8701296 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, Quiet.now quiet b.kept.frame, ite_eq_left (by decide)]
  refine ⟨Canonical.read user (by
    simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  go_step text 217 run [known% h 96 8 x.ptr, known% h 72 8 (word x.bytes.length),
    known% h 80 8 (word x.cap)]
  refine ⟨h.get user 96 8 (by decide), h.get user 72 8 (by decide), h.get user 80 8 (by decide),
    ?_⟩
  subst eq1 eq2
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, r3, r0⟩, ⟨rfl, rfl, rfl⟩, b, e1.trans e2, header_read _ _ _ _⟩

/-- PushInt pushes the bytes to a table with room and returns. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (spilled link stk x)
      cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 217) sp g s)
    (row : s.regs 0 = stk ∧ s.regs 9 = word (xs.length + 1) ∧ s.regs 10 = main)
    (r : Bytes x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧
      StackStage p H layout rs sp g depth I start first stk main slots (spilled link stk x)
        cost (x :: xs) u.mem := by
  obtain ⟨ptr, size, room⟩ := r
  obtain ⟨r0, r9, r10⟩ := row
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_row user code quiet text run b free here 8701296 x ptr size room [r0, r9, r10]
  have k := b.stage.kept
  have ret := known% k 112 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 104 8 (by decide), k.get user 112 8 (by decide),
    by rwa [show readLE _ (sp + 112#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.NumberPush
