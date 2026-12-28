import BtcLean.Impl.ISA.RV64.MethodGrow
import BtcLean.Impl.ISA.RV64.MethodOverBlocks
import BtcLean.Impl.ISA.RV64.MethodRow

/-!
  # OverN with a full table on RV64

  If the table is full, OverN calls growslice before it pushes the copy. The
  blocks before the call and after it are here.

  Checked claims:
  * OverN keeps the record of the item in its frame and calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * It pushes the copy to a table with room, also right after the call.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Over

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (header_read)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Method.Copy (Test Loaded)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g stk main new link : Word}
  {depth slots cost k n cap : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The words of the frame during the call of growslice: the record of the item and the number of
passes left. -/
abbrev spilled (link stk : Word) (n k : Nat) (x : Item) : Segwit.Fields :=
  (104, 8, x.ptr) :: (88, 8, word x.bytes.length) :: (96, 8, word x.cap) ::
    (84, 4, (BitVec.ofNat 32 k).zeroExtend 64) :: kept link stk n

/-- With a full table OverN asks growslice for a longer one. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      ((84, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk n) cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (run : Runs (here + 260) sp g s)
    (r : Loaded stk n (k + 1) x s.regs) (full : xs.length = slots) (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled link stk n (k + 1) x) 0 m ∧
      Enters btcdRV64GrowSliceTrampolineBase (here + 302) sp g m u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  subst full
  obtain rfl := r.stack
  rv_step text run [r.fine]
  rw [ite_eq_right (by decide)]
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_right (full_array small)]
  rv_step text run [r.room]
  rv_put code h text 96 (word x.cap) rfl
  rv_step text run [r.size]
  rv_put code h text 88 (word x.bytes.length) rfl
  rv_step text run [r.ptr]
  rv_put code h text 104 x.ptr rfl
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 1902224#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call OverN stores the new table in the header and loads its registers again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled link stk n k x) cost s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (quiet : Quiet p I start)
    (run : Runs (here + 302) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word (slots + 1))
    (r12 : s.regs 12 = word cap) (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 s.mem)
    (lined : stk.toNat % 8 = 0) (mine : (stk, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 358) sp g u ∧ Test stk n k u.regs ∧
      (u.regs 15 = word (slots + 1) ∧ u.regs 16 = new ∧ u.regs 7 = x.ptr ∧
        u.regs 9 = word x.bytes.length ∧ u.regs 6 = word x.cap ∧ u.regs 8 = 24) ∧
      Stage p H layout rs sp g depth I start first (kept link stk n) cost u.mem ∧
      GoSpent H sp [(stk, 24)] 0 s.mem u.mem ∧
      readLE u.mem stk 8 = new ∧ readLE u.mem (stk + 16) 8 = word cap ∧
        readLE u.mem (stk + 8) 8 = readLE s.mem (stk + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cover : ∃ r ∈ rs, Inside (stk, 24) r := ⟨_, mine, .refl _⟩
  rv_step text run [rv_known% h 144 8 stk, r12]
  refine ⟨h.load 144 (by decide) rfl, ?_⟩
  refine b.poke code header cover 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8206704 = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, Quiet.now quiet b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) cover 0 (BitVec.add_zero _).symm (by decide) lined
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  rv_step text 358 run [r10, r11, rv_known% h 80 4 ((BitVec.ofNat 32 n).zeroExtend 64),
    rv_known% h 96 8 (word x.cap), rv_known% h 104 8 x.ptr,
    rv_known% h 88 8 (word x.bytes.length), rv_known% h 144 8 stk,
    rv_known% h 84 4 ((BitVec.ofNat 32 k).zeroExtend 64)]
  refine ⟨h.get 80 4 (by decide) rfl (by decide) (by decide), h.load 96 (by decide) rfl,
    h.load 104 (by decide) rfl, h.load 88 (by decide) rfl, h.load 144 (by decide) rfl,
    h.get 84 4 (by decide) rfl (by decide) (by decide), ?_⟩
  subst eq1 eq2
  refine ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    b.forget fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem))), e1.trans e2,
    header_read _ _ _ _⟩ <;> simp only [BtcLean.Impl.Btcd.RiscV.put] <;> bv_decide

/-- OverN pushes the copy to a table with room and counts it. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk n) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64OverN)) (quiet : Quiet p I start)
    (run : Runs (here + 358) sp g s) (free : xs.length < slots) (r : Test stk n (k + 1) s.regs)
    (row : s.regs 15 = word (xs.length + 1) ∧ s.regs 16 = main ∧ s.regs 7 = x.ptr ∧
      s.regs 9 = word x.bytes.length ∧ s.regs 6 = word x.cap ∧ s.regs 8 = 24) :
    CheckedArrives p s fun u => Runs (here + 120) sp g u ∧ Test stk n k u.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk n) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  obtain ⟨r15, r16, r7, r9, r6, r8⟩ := row
  rv_row code quiet text run b free main here 8206704 x r7 r9 r6 [r.stack, r15, r16, r8]
  rv_step text 120 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩,
    ⟨r.stack, r.index, last_low r.left (Nat.succ_pos k)⟩, b⟩

end BtcLean.Impl.ISA.RV64.Method.Over
