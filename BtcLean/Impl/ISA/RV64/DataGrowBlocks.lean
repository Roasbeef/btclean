import BtcLean.Impl.ISA.RV64.LoopDispatch
import BtcLean.Impl.ISA.RV64.MethodGrow
import BtcLean.Impl.ISA.RV64.MethodRow

/-!
  # The data pushes of the dispatcher with a full table on RV64

  The dispatcher has its own code for OP_0 and for the opcodes that push bytes
  of the script. If the table is full, this code calls growslice. The blocks
  before the call and after it are here.

  Checked claims:
  * If the table has room, both blocks go to their stores.
  * If it is full, they call growslice, and after the call they store the
    address and the capacity of the new table.
  * Then they push the item and return nil.
-/

namespace BtcLean.Impl.ISA.RV64.Method.DataPush

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (header_read)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The frame of the dispatcher. -/
abbrev layout : Layout := ⟨104, 40⟩

/-- The start of its code. -/
abbrev here : Word := btcdRV64DispatchOpcodeBase

variable {p : Permissions} {H : GoHeap} {sp g vm main new link : Word}
  {depth slots cost cap : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {l : Segwit.Fields} {xs : List Item} {x : Item} {s : State}

/-- The words of the frame: the engine and the link of the caller. -/
abbrev saves (vm link : Word) : Segwit.Fields := [(112, 8, vm), (0, 8, link)]

/-- These words and the record of the pushed bytes. -/
abbrev spilled (vm link : Word) (x : Item) : Segwit.Fields :=
  [(136, 8, word x.bytes.length), (144, 8, word x.cap), (128, 8, x.ptr), (112, 8, vm),
    (0, 8, link)]

/-- The registers before the stores of OP_0: the engine, the table and the new depth. -/
def EmptyRow (vm main : Word) (n : Nat) (r : Nat → Word) : Prop :=
  r 10 = vm ∧ r 6 = main ∧ r 11 = word (n + 1)

/-- The registers that hold the record of the bytes. -/
def Bytes (x : Item) (r : Nat → Word) : Prop :=
  r 12 = x.ptr ∧ r 13 = word x.bytes.length ∧ r 14 = word x.cap

/-- If the table has room, the block of a data push goes to its stores. -/
theorem bytes_fits
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (run : Runs (here + 242) sp g s)
    (at_ : s.regs 10 = vm) (r : Bytes x s.regs) (free : xs.length < slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => Runs (here + 334) sp g u ∧ EmptyRow vm main xs.length u.regs ∧
      Bytes x u.regs ∧ u.mem = s.mem := by
  subst at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 10 + 288 + 8 = s.regs 10 + 296 := by bv_decide
  have e16 : s.regs 10 + 288 + 16 = s.regs 10 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_left (fits_array free small)]
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, rfl, rfl⟩, r, rfl⟩

/-- With a full table a data push asks growslice for a longer one. -/
theorem bytes_asks
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (saves vm link)
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (run : Runs (here + 242) sp g s)
    (at_ : s.regs 10 = vm) (r : Bytes x s.regs) (full : xs.length = slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled vm link x) 0 m ∧
      Enters btcdRV64GrowSliceTrampolineBase (here + 286) sp g m u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  subst full at_
  obtain ⟨ptr, size, room⟩ := r
  have ex := code.1
  have h := b.stage.kept.rebase
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 10 + 288 + 8 = s.regs 10 + 296 := by bv_decide
  have e16 : s.regs 10 + 288 + 16 = s.regs 10 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_right (full_array small)]
  rv_step text run [ptr]
  rv_put code h text 128 x.ptr rfl
  rv_step text run [room]
  rv_put code h text 144 (word x.cap) rfl
  rv_step text run [size]
  rv_put code h text 136 (word x.bytes.length) rfl
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 1930424#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call a data push stores the new table in the header and loads the record again. -/
theorem bytes_renews
    (b : Stage p H layout rs sp g depth I start first (spilled vm link x) cost s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (quiet : Quiet p I start)
    (run : Runs (here + 286) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word (slots + 1))
    (r12 : s.regs 12 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (lined : (vm + 288).toNat % 8 = 0) (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 334) sp g u ∧ EmptyRow vm new slots u.regs ∧
      Bytes x u.regs ∧
      Stage p H layout rs sp g depth I start first (saves vm link) cost u.mem ∧
      GoSpent H sp [(vm + 288, 24)] 0 s.mem u.mem ∧
      readLE u.mem (vm + 288) 8 = new ∧ readLE u.mem (vm + 288 + 16) 8 = word cap ∧
        readLE u.mem (vm + 288 + 8) 8 = readLE s.mem (vm + 288 + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have e16 : vm + 304 = vm + 288 + 16 := by bv_decide
  refine from_pc run.pc ?_
  have cover : ∃ r ∈ rs, Inside (vm + 288, 24) r := ⟨_, mine, .refl _⟩
  rv_step text run [rv_known% h 112 8 vm, r12]
  refine ⟨h.load 112 (by decide) rfl, ?_⟩
  rw [e16]
  refine b.poke code header cover 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8234904 = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, Quiet.now quiet b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) cover 0 (BitVec.add_zero _).symm (by decide) lined
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  rv_step text 334 run [rv_known% h 128 8 x.ptr, rv_known% h 136 8 (word x.bytes.length),
    rv_known% h 144 8 (word x.cap)]
  refine ⟨h.load 128 (by decide) rfl, h.load 136 (by decide) rfl, h.load 144 (by decide) rfl, ?_⟩
  subst eq1 eq2
  refine ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, r10, r11⟩, ⟨rfl, rfl, rfl⟩,
    b.forget (by simp), e1.trans e2, ?_⟩
  dsimp only
  rw [show vm + 296#64 = vm + 288 + 8 by bv_decide, show vm + 304#64 = vm + 288 + 16 from e16]
  exact header_read _ _ _ _

/-- A data push stores its item in a table with room and clears the result. -/
theorem bytes_appends
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (quiet : Quiet p I start)
    (run : Runs (here + 334) sp g s) (row : EmptyRow vm main xs.length s.regs)
    (r : Bytes x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 392) sp g u ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost (x :: xs)
        u.mem := by
  obtain ⟨eng, r6, r11⟩ := row
  obtain ⟨ptr, size, room⟩ := r
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_row code quiet text run b free main here 8234904 x ptr size room [r6, r11, eng]
  rv_step text 392 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, b⟩

/-- If the table has room, the block of OP_0 goes to its stores. -/
theorem empty_fits
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (run : Runs (here + 100) sp g s)
    (at_ : s.regs 10 = vm) (free : xs.length < slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => Runs (here + 178) sp g u ∧ EmptyRow vm main xs.length u.regs ∧
      u.mem = s.mem := by
  subst at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 10 + 288 + 8 = s.regs 10 + 296 := by bv_decide
  have e16 : s.regs 10 + 288 + 16 = s.regs 10 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_left (fits_array free small)]
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- With a full table OP_0 asks growslice for a longer one. -/
theorem empty_asks
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (run : Runs (here + 100) sp g s)
    (at_ : s.regs 10 = vm) (full : xs.length = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u =>
      Enters btcdRV64GrowSliceTrampolineBase (here + 136) sp g s.mem u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  subst full at_
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 10 + 288 + 8 = s.regs 10 + 296 := by bv_decide
  have e16 : s.regs 10 + 288 + 16 = s.regs 10 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_right (full_array small)]
  rv_step text run []
  exact ⟨_, .refl, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 1930424#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call OP_0 stores the new table in the header. -/
theorem empty_renews
    (b : Stage p H layout rs sp g depth I start first (saves vm link) cost s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (quiet : Quiet p I start)
    (run : Runs (here + 136) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word (slots + 1))
    (r12 : s.regs 12 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (lined : (vm + 288).toNat % 8 = 0) (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 178) sp g u ∧ EmptyRow vm new slots u.regs ∧
      Stage p H layout rs sp g depth I start first (saves vm link) cost u.mem ∧
      GoSpent H sp [(vm + 288, 24)] 0 s.mem u.mem ∧
      readLE u.mem (vm + 288) 8 = new ∧ readLE u.mem (vm + 288 + 16) 8 = word cap ∧
        readLE u.mem (vm + 288 + 8) 8 = readLE s.mem (vm + 288 + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have e16 : vm + 304 = vm + 288 + 16 := by bv_decide
  refine from_pc run.pc ?_
  have cover : ∃ r ∈ rs, Inside (vm + 288, 24) r := ⟨_, mine, .refl _⟩
  rv_step text run [rv_known% h 112 8 vm, r12]
  refine ⟨h.load 112 (by decide) rfl, ?_⟩
  rw [e16]
  refine b.poke code header cover 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8234904 = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, Quiet.now quiet b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) cover 0 (BitVec.add_zero _).symm (by decide) lined
    fun m2 eq2 b e2 text => ?_
  rv_step text 178 run []
  subst eq1 eq2
  refine ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, r10, r11⟩, b, e1.trans e2, ?_⟩
  dsimp only
  rw [show vm + 296#64 = vm + 288 + 8 by bv_decide, show vm + 304#64 = vm + 288 + 16 from e16]
  exact header_read _ _ _ _

/-- OP_0 stores the empty item in a table with room and clears the result. -/
theorem empty_appends
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DispatchOpcode)) (quiet : Quiet p I start)
    (run : Runs (here + 178) sp g s) (row : EmptyRow vm main xs.length s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 232) sp g u ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots l cost
        (⟨0, 0, []⟩ :: xs) u.mem := by
  obtain ⟨eng, r6, r11⟩ := row
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_row code quiet text run b free main here 8234904 ⟨0, 0, []⟩ rfl rfl rfl [r6, r11, eng]
  rv_step text 232 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, b⟩

end BtcLean.Impl.ISA.RV64.Method.DataPush
