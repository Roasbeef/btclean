import BtcLean.Impl.ISA.X86.OverBlocks
import BtcLean.Impl.ISA.X86.PayToHashSetFull
import BtcLean.Impl.ISA.X86.StackGrow
import BtcLean.Impl.ISA.X86.StackRow

/-!
  # OverN with a full table on x86-64

  If the table is full, OverN calls growslice before it pushes the copy. The
  blocks before the call and after it are here.

  Checked claims:
  * OverN keeps the record of the item in its frame and calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * It pushes the copy to a table with room, also right after the call.
-/

namespace BtcLean.Impl.ISA.X86.Over

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g stk main new link : Word}
  {depth slots cost i k cap : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The words of the frame during the call of growslice: the record of the item and the number of
passes left. -/
abbrev spilled (link stk : Word) (i k : Nat) (x : Item) : Segwit.Fields :=
  (88, 8, x.ptr) :: (72, 8, word x.bytes.length) :: (80, 8, word x.cap) ::
    (68, 4, (BitVec.ofNat 32 k).zeroExtend 64) :: kept link stk i

/-- With a full table OverN asks growslice for a longer one. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      ((68, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 288) sp g s) (r : Loaded stk i (k + 1) x s.regs) (full : xs.length = slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled link stk i (k + 1) x) 0 m ∧
      Enters btcdAMD64GrowSliceBase (here + 357) sp g m u ∧ u.regs 0 = main ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  subst full
  obtain rfl := r.stack
  go_step text run [r.fine]
  rw [ite_eq_right (by decide)]
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_right (by simpa using PayToHash.Set.full_table small)]
  go_step text run [r.room]
  go_put user code h text 80 8 (word x.cap) rfl
  go_step text run [r.size]
  go_put user code h text 72 8 (word x.bytes.length) rfl
  go_step text run [r.ptr]
  go_put user code h text 88 8 (x.ptr) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2240384#64 = GoElement.bytes.base by decide⟩

/-- After the call OverN stores the new table in the header and loads its registers again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled link stk i k x) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p) (quiet : Quiet p I start)
    (run : Runs (here + 357) sp g s) (r0 : s.regs 0 = new) (r3 : s.regs 3 = word (slots + 1))
    (r1 : s.regs 1 = word cap) (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 s.mem)
    (mine : (stk, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 436) sp g u ∧
      (u.regs 0 = stk ∧ (u.regs 2).truncate 32 = BitVec.ofNat 32 i ∧
        (u.regs 3).truncate 32 = BitVec.ofNat 32 k) ∧
      (u.regs 9 = word (slots + 1) ∧ u.regs 12 = new ∧ u.regs 10 = x.ptr ∧
        u.regs 11 = word x.bytes.length ∧ u.regs 8 = word x.cap) ∧
      Stage p H layout rs sp g depth I start first (kept link stk i) cost u.mem ∧
      GoEffect p writerAssert H sp [(stk, 24)] 0 s.mem u.mem ∧
      readLE u.mem stk 8 = new ∧ readLE u.mem (stk + 16) 8 = word cap ∧
        readLE u.mem (stk + 8) 8 = readLE s.mem (stk + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 136 8 stk, r1]
  refine ⟨h.get user 136 8 (by decide), ?_⟩
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8623472 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, Quiet.now quiet b.kept.frame, ite_eq_left (by decide)]
  refine ⟨Canonical.read user (by
    simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  go_step text 436 run [known% h 64 4 ((BitVec.ofNat 32 i).zeroExtend 64), r0, r3,
    known% h 80 8 (word x.cap), known% h 88 8 (x.ptr), known% h 72 8 (word x.bytes.length),
    known% h 136 8 stk, known% h 68 4 ((BitVec.ofNat 32 k).zeroExtend 64)]
  refine ⟨h.get user 64 4 (by decide), h.get user 80 8 (by decide), h.get user 88 8 (by decide),
    h.get user 72 8 (by decide), h.get user 136 8 (by decide), h.get user 68 4 (by decide), ?_⟩
  subst eq1 eq2
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    b.forget fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem))), e1.trans e2,
    header_read _ _ _ _⟩ <;> simp [put]

/-- OverN pushes the copy to a table with room and counts it. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 436) sp g s) (free : xs.length < slots)
    (regs : s.regs 0 = stk ∧ (s.regs 2).truncate 32 = BitVec.ofNat 32 i ∧
      (s.regs 3).truncate 32 = BitVec.ofNat 32 (k + 1))
    (row : s.regs 9 = word (xs.length + 1) ∧ s.regs 12 = main ∧ s.regs 10 = x.ptr ∧
      s.regs 11 = word x.bytes.length ∧ s.regs 8 = word x.cap) :
    CheckedArrives p s fun u => Runs (here + 112) sp g u ∧ Test stk i k u.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  obtain ⟨r0, r2, r3⟩ := regs
  obtain ⟨r9, r12, r10, r11, r8⟩ := row
  go_row user code quiet text run b free here 8623472 x r10 r11 r8 [r0, r9, r12]
  go_step text 112 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨r0, r2, by simpa [put] using less_low r3⟩, b⟩

end BtcLean.Impl.ISA.X86.Over
