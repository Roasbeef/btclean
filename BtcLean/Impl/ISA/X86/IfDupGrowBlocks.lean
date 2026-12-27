import BtcLean.Impl.ISA.X86.IfDupBlocks
import BtcLean.Impl.ISA.X86.PayToHashSetFull
import BtcLean.Impl.ISA.X86.StackGrow
import BtcLean.Impl.ISA.X86.StackRow

/-!
  # OP_IFDUP with a full table on x86-64

  If the table is full, the function calls growslice before it pushes the copy.
  The blocks before the call and after it are here.

  Checked claims:
  * The function keeps the record of the item in its frame and calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * Then it pushes the copy to the new table and returns nil.
-/

namespace BtcLean.Impl.ISA.X86.IfDup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm main new link : Word}
  {depth slots cost cap : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs : List Item} {x : Item} {s : State}

/-- The words of the frame during the call of growslice: the record of the item and the engine. -/
abbrev spilled (link vm : Word) (x : Item) : Segwit.Fields :=
  [(80, 8, x.ptr), (64, 8, word x.bytes.length), (72, 8, word x.cap), (160, 8, vm), (120, 8, link)]

/-- With a full table the function asks growslice for a longer one. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots
      [(160, 8, vm), (120, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 219) sp g s) (r : Loaded vm x s.regs) (full : xs.length = slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled link vm x) 0 m ∧
      Enters btcdAMD64GrowSliceBase (here + 281) sp g m u ∧ u.regs 0 = main ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  subst full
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
  rw [ite_eq_right (by simpa using PayToHash.Set.full_table small)]
  go_step text run [room]
  go_put user code h text 72 8 (word x.cap) rfl
  go_step text run [size]
  go_put user code h text 64 8 (word x.bytes.length) rfl
  go_step text run [ptr]
  go_put user code h text 80 8 (x.ptr) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2291328#64 = GoElement.bytes.base by decide⟩

/-- After the call the function stores the new table in the header and loads the record again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled link vm x) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 281) sp g s) (r0 : s.regs 0 = new) (r3 : s.regs 3
      = word (slots + 1))
    (r1 : s.regs 1 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 349) sp g u ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 0 = new) ∧ Loaded vm x u.regs ∧
      Stage p H layout rs sp g depth I start first [(120, 8, link)] cost u.mem ∧
      GoEffect p writerAssert H sp [(vm + 288, 24)] 0 s.mem u.mem ∧
      readLE u.mem (vm + 288) 8 = new ∧ readLE u.mem (vm + 288 + 16) 8 = word cap ∧
        readLE u.mem (vm + 288 + 8) 8 = readLE s.mem (vm + 288 + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have e16 : vm + 304 = vm + 288 + 16 := by bv_decide
  refine from_pc run.pc ?_
  go_step text run [known% h 160 8 vm, r1]
  refine ⟨h.get user 160 8 (by decide), ?_⟩
  rw [e16]
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8674416 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, Quiet.now quiet b.kept.frame, ite_eq_left (by decide)]
  refine ⟨Canonical.read user (by
    simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  go_step text 349 run [known% h 72 8 (word x.cap), known% h 80 8 (x.ptr),
    known% h 64 8 (word x.bytes.length)]
  refine ⟨h.get user 80 8 (by decide), h.get user 64 8 (by decide), h.get user 72 8 (by decide),
    ?_⟩
  subst eq1 eq2
  have e8 : vm + 296#64 = vm + 288 + 8 := by bv_decide
  have e16 : vm + 304#64 = vm + 288 + 16 := by bv_decide
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨r3, r0⟩, ⟨rfl, rfl, rfl, rfl⟩, b.forget (by simp), e1.trans e2, ?_⟩
  dsimp only
  rw [e8, e16]
  exact header_read _ _ _ _

/-- The function pushes the copy to a table with room and returns nil. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(120, 8, link)]
      cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 349) sp g s) (row : s.regs 3 = word (xs.length + 1) ∧ s.regs 0 = main)
    (r : Loaded vm x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 0 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(120, 8, link)]
        cost (x :: xs) u.mem := by
  obtain ⟨ptr, size, room, eng⟩ := r
  obtain ⟨r3, r0⟩ := row
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_row user code quiet text run b free here 8674416 x ptr size room [r0, r3, eng]
  have k := b.stage.kept
  have ret := known% k 120 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE _ (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.IfDup
