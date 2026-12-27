import BtcLean.Impl.ISA.X86.LoopDispatch
import BtcLean.Impl.ISA.X86.PayToHashSetFull
import BtcLean.Impl.ISA.X86.StackGrow
import BtcLean.Impl.ISA.X86.StackRow

/-!
  # The data pushes of the dispatcher with a full table on x86-64

  The dispatcher has its own code for OP_0 and for the opcodes that push bytes
  of the script. If the table is full, this code calls growslice. The blocks
  before the call and after it are here.

  Checked claims:
  * If the table has room, both blocks go to their stores.
  * If it is full, they call growslice, and after the call they store the
    address and the capacity of the new table.
  * Then they push the item and return nil.
-/

namespace BtcLean.Impl.ISA.X86.DataPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- The frame of the dispatcher. -/
abbrev layout : Layout := ⟨104, 40⟩

/-- The start of its code. -/
abbrev here : Word := btcdAMD64DispatchOpcodeBase

variable {p : Permissions} {H : GoHeap} {sp g vm main new : Word}
  {depth slots cost cap : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {l : Segwit.Fields} {xs : List Item} {x : Item} {s : State}

/-- The words of the frame: the engine and the record of the pushed bytes. -/
abbrev spilled (vm : Word) (x : Item) : Segwit.Fields :=
  [(112, 8, vm), (128, 8, x.ptr), (136, 8, word x.bytes.length), (144, 8, word x.cap)]

/-- The registers before the stores of OP_0: the engine, the table and the new depth. -/
def EmptyRow (vm main : Word) (n : Nat) (r : Nat → Word) : Prop :=
  r 0 = vm ∧ r 2 = main ∧ r 3 = word (n + 1)

/-- The registers before the stores of a data push. -/
def BytesRow (vm main : Word) (n : Nat) (x : Item) (r : Nat → Word) : Prop :=
  r 0 = vm ∧ r 8 = main ∧ r 3 = word (n + 1) ∧ r 1 = x.ptr ∧ r 7 = word x.bytes.length ∧
    r 6 = word x.cap

/-- If the table has room, the block of a data push goes to its stores. -/
theorem bytes_fits
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (run : Runs (here + 236) sp g s) (at_ : s.regs 0 = vm)
    (r : s.regs 1 = x.ptr ∧ s.regs 7 = word x.bytes.length ∧ s.regs 6 = word x.cap)
    (free : xs.length < slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => Runs (here + 370) sp g u ∧
      BytesRow vm main xs.length x u.regs ∧ u.mem = s.mem := by
  subst at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 0 + 288 + 8 = s.regs 0 + 296 := by bv_decide
  have e16 : s.regs 0 + 288 + 16 = s.regs 0 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_left (fits_array free small)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl, r⟩, rfl⟩

/-- With a full table a data push asks growslice for a longer one. -/
theorem bytes_asks
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 236) sp g s) (at_ : s.regs 0 = vm)
    (full : xs.length = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => Enters btcdAMD64GrowSliceBase (here + 293) sp g s.mem u ∧
      u.regs 0 = main ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  subst full at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 0 + 288 + 8 = s.regs 0 + 296 := by bv_decide
  have e16 : s.regs 0 + 288 + 16 = s.regs 0 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_right (by simpa using PayToHash.Set.full_table small)]
  go_step text run []
  exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2273632#64 = GoElement.bytes.base by decide⟩

/-- After the call a data push stores the new table in the header and loads the record again. -/
theorem bytes_renews (b : Stage p H layout rs sp g depth I start first (spilled vm x) cost s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 293) sp g s) (r0 : s.regs 0 = new)
    (r3 : s.regs 3 = word (slots + 1)) (r1 : s.regs 1 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 370) sp g u ∧ BytesRow vm new slots x u.regs ∧
      Stage p H layout rs sp g depth I start first (spilled vm x) cost u.mem ∧
      GoEffect p writerAssert H sp [(vm + 288, 24)] 0 s.mem u.mem ∧
      readLE u.mem (vm + 288) 8 = new ∧ readLE u.mem (vm + 288 + 16) 8 = word cap ∧
        readLE u.mem (vm + 288 + 8) 8 = readLE s.mem (vm + 288 + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have e16 : vm + 304 = vm + 288 + 16 := by bv_decide
  refine from_pc run.pc ?_
  go_step text run [known% h 112 8 vm, r1]
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  rw [e16]
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8656720 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, Quiet.now quiet b.kept.frame, ite_eq_left (by decide)]
  refine ⟨Canonical.read user (by
    simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  go_step text 370 run [known% h 128 8 (x.ptr), known% h 136 8 (word x.bytes.length),
    known% h 144 8 (word x.cap)]
  refine ⟨h.get user 128 8 (by decide), h.get user 144 8 (by decide), h.get user 136 8 (by decide),
    ?_⟩
  subst eq1 eq2
  have e8 : vm + 296#64 = vm + 288 + 8 := by bv_decide
  have e16 : vm + 304#64 = vm + 288 + 16 := by bv_decide
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, r0, r3, rfl, rfl, rfl⟩, b, e1.trans e2, ?_⟩
  dsimp only
  rw [e8, e16]
  exact header_read _ _ _ _

/-- A data push stores its item in a table with room and clears the result. -/
theorem bytes_appends
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 370) sp g s)
    (row : BytesRow vm main xs.length x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 426) sp g u ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost (x :: xs)
        u.mem := by
  obtain ⟨eng, r8, r3, ptr, size, room⟩ := row
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_row user code quiet text run b free here 8656720 x ptr size room [r8, r3, eng]
  go_step text 426 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, b⟩

/-- If the table has room, the block of OP_0 goes to its stores. -/
theorem empty_fits
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (run : Runs (here + 61) sp g s) (at_ : s.regs 0 = vm) (free : xs.length < slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => Runs (here + 166) sp g u ∧ EmptyRow vm main xs.length u.regs ∧
      u.mem = s.mem := by
  subst at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 0 + 288 + 8 = s.regs 0 + 296 := by bv_decide
  have e16 : s.regs 0 + 288 + 16 = s.regs 0 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_left (fits_array free small)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl⟩, rfl⟩

/-- With a full table OP_0 asks growslice for a longer one. -/
theorem empty_asks
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 61) sp g s) (at_ : s.regs 0 = vm)
    (full : xs.length = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => Enters btcdAMD64GrowSliceBase (here + 110) sp g s.mem u ∧
      u.regs 0 = main ∧
      (u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  subst full at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 0 + 288 + 8 = s.regs 0 + 296 := by bv_decide
  have e16 : s.regs 0 + 288 + 16 = s.regs 0 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load16, load8, load0, ?_⟩
  rw [ite_eq_right (by simpa using PayToHash.Set.full_table small)]
  go_step text run []
  exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2273632#64 = GoElement.bytes.base by decide⟩

/-- After the call OP_0 stores the new table in the header. -/
theorem empty_renews (b : Stage p H layout rs sp g depth I start first (spilled vm x) cost s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 110) sp g s) (r0 : s.regs 0 = new)
    (r3 : s.regs 3 = word (slots + 1)) (r1 : s.regs 1 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 166) sp g u ∧ EmptyRow vm new slots u.regs ∧
      Stage p H layout rs sp g depth I start first (spilled vm x) cost u.mem ∧
      GoEffect p writerAssert H sp [(vm + 288, 24)] 0 s.mem u.mem ∧
      readLE u.mem (vm + 288) 8 = new ∧ readLE u.mem (vm + 288 + 16) 8 = word cap ∧
        readLE u.mem (vm + 288 + 8) 8 = readLE s.mem (vm + 288 + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have e16 : vm + 304 = vm + 288 + 16 := by bv_decide
  refine from_pc run.pc ?_
  go_step text run [known% h 112 8 vm, r1]
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  rw [e16]
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8656720 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, Quiet.now quiet b.kept.frame, ite_eq_left (by decide)]
  refine ⟨Canonical.read user (by
    simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  go_step text 166 run []
  subst eq1 eq2
  have e8 : vm + 296#64 = vm + 288 + 8 := by bv_decide
  have e16 : vm + 304#64 = vm + 288 + 16 := by bv_decide
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, r0, r3⟩, b, e1.trans e2, ?_⟩
  dsimp only
  rw [e8, e16]
  exact header_read _ _ _ _

/-- OP_0 stores the empty item in a table with room and clears the result. -/
theorem empty_appends
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DispatchOpcode)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 166) sp g s)
    (row : EmptyRow vm main xs.length s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 230) sp g u ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost
        (⟨0, 0, []⟩ :: xs) u.mem := by
  obtain ⟨eng, r2, r3⟩ := row
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_row user code quiet text run b free here 8656720 ⟨0, 0, []⟩ rfl rfl rfl [r2, r3, eng]
  go_step text 230 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.DataPush
