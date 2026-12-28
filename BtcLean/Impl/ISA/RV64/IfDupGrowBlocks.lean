import BtcLean.Impl.ISA.RV64.IfDupBlocks
import BtcLean.Impl.ISA.RV64.MethodGrow
import BtcLean.Impl.ISA.RV64.MethodRow

/-!
  # OP_IFDUP with a full table on RV64

  If the table is full, the function calls growslice before it pushes the copy.
  The blocks before the call and after it are here.

  Checked claims:
  * The function keeps the record of the item in its frame and calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * Then it pushes the copy to the new table and returns nil.
-/

namespace BtcLean.Impl.ISA.RV64.Method.IfDup

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (header_read)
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
  [(96, 8, x.ptr), (80, 8, word x.bytes.length), (88, 8, word x.cap), (168, 8, vm), (0, 8, link)]

/-- With a full table the function asks growslice for a longer one. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots
      [(168, 8, vm), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (run : Runs (here + 208) sp g s)
    (r : Loaded vm x s.regs) (full : xs.length = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled link vm x) 0 m ∧
      Enters btcdRV64GrowSliceTrampolineBase (here + 250) sp g m u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  subst full
  obtain ⟨ptr, size, room, record, rfl⟩ := r
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 14 + 288 + 8 = s.regs 14 + 296 := by bv_decide
  have e16 : s.regs 14 + 288 + 16 = s.regs 14 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_right (full_array small)]
  rv_step text run [room]
  rv_put code h text 88 (word x.cap) rfl
  rv_step text run [size]
  rv_put code h text 80 (word x.bytes.length) rfl
  rv_step text run [ptr]
  rv_put code h text 96 x.ptr rfl
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 1944048#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call the function stores the new table in the header and loads the record again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled link vm x) cost s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (quiet : Quiet p I start)
    (run : Runs (here + 250) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word (slots + 1))
    (r12 : s.regs 12 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (lined : (vm + 288).toNat % 8 = 0) (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 298) sp g u ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 10 = new) ∧ Loaded vm x u.regs ∧
      Stage p H layout rs sp g depth I start first [(0, 8, link)] cost u.mem ∧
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
  rv_step text run [rv_known% h 168 8 vm, r12]
  refine ⟨h.load 168 (by decide) rfl, ?_⟩
  rw [e16]
  refine b.poke code header cover 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8248528 = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, Quiet.now quiet b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) cover 0 (BitVec.add_zero _).symm (by decide) lined
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  rv_step text 298 run [rv_known% h 96 8 x.ptr, rv_known% h 80 8 (word x.bytes.length),
    rv_known% h 88 8 (word x.cap)]
  refine ⟨h.load 96 (by decide) rfl, h.load 80 (by decide) rfl, h.load 88 (by decide) rfl, ?_⟩
  subst eq1 eq2
  refine ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨r11, r10⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    b.forget (by simp), e1.trans e2, ?_⟩
  dsimp only
  rw [show vm + 296#64 = vm + 288 + 8 by bv_decide, show vm + 304#64 = vm + 288 + 16 from e16]
  exact header_read _ _ _ _

/-- The function pushes the copy to a table with room and returns nil. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(0, 8, link)]
      cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpIfDup)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 298) sp g s)
    (row : s.regs 11 = word (xs.length + 1) ∧ s.regs 10 = main) (r : Loaded vm x s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 10 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(0, 8, link)]
        cost (x :: xs) u.mem := by
  obtain ⟨ptr, size, room, record, rfl⟩ := r
  obtain ⟨r11, r10⟩ := row
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_row code quiet text run b free main here 8248528 x ptr size room [r11, r10, record]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, b⟩

end BtcLean.Impl.ISA.RV64.Method.IfDup
