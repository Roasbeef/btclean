import BtcLean.Impl.ISA.RV64.MethodGrow
import BtcLean.Impl.ISA.RV64.MethodMakes
import BtcLean.Impl.ISA.RV64.MethodRow
import BtcLean.Impl.ISA.RV64.PushNumberLoop

/-!
  # PushInt with a full table on RV64

  If the table is full, PushInt calls growslice before it pushes the bytes of
  the number. The blocks before the call and after it are here.

  Checked claims:
  * For zero the routine asks for no buffer. For every other number it asks for
    nine bytes and fills them with the encoding.
  * PushInt keeps the record of the bytes in its frame and calls growslice.
  * After the call it stores the address and the capacity of the new table.
  * Then it pushes the bytes to a table with room and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Method.NumberPush

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (header_read)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (encode)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64PushIntBase

/-- The frame of the routine and its two argument slots. -/
abbrev layout : Layout := ⟨120, 16⟩

/-- The words that the routine keeps in its frame when it asks for a buffer. -/
abbrev saved (v stk link : Word) : Segwit.Fields :=
  [(104, 8, if v.toInt < 0 then -v else v), (136, 8, v), (128, 8, stk), (0, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g stk main new link v buf : Word}
  {depth slots cost cap k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {x : Item} {s : State} {n : Int}

/-- The registers before the push hold the address, the length and the capacity of the bytes. -/
def Bytes (x : Item) (r : Nat → Word) : Prop :=
  r 5 = x.ptr ∧ r 6 = word x.bytes.length ∧ r 7 = word x.cap

/-- For zero the routine goes on with an empty slice. -/
theorem zero (h : Kept p H layout sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64PushInt)) (run : Runs here (sp + word 120) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk) (none : s.regs 11 = 0) :
    CheckedArrives p s fun u => Runs (here + 90) sp g u ∧
      Kept p H layout sp g depth I start first [(128, 8, stk), (0, 8, link)] cost u.mem ∧
      u.regs 10 = stk ∧ Bytes ⟨0, 0, []⟩ u.regs := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 120 120 back
  rv_step text run [at_]
  rv_put code h text 128 stk rfl
  rv_step text run [none]
  rw [ite_eq_left (by decide)]
  rv_step text 90 run []
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, h, at_, rfl, rfl, rfl⟩

/-- For another number it asks for a buffer. -/
theorem asks (h : Kept p H layout sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64PushInt)) (run : Runs here (sp + word 120) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk) (arg : s.regs 11 = v) (some' : v ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved v stk link) cost m ∧
      Enters btcdRV64MakeSliceTrampolineBase (here + 74) sp g m u ∧
      u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = 0 ∧ u.regs 12 = word 9 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 120 120 back
  rv_step text run [at_]
  rv_put code h text 128 stk rfl
  rv_step text run [arg]
  rw [ite_eq_right (by simpa using some')]
  rv_step text run [arg]
  rv_put code h text 136 v rfl
  rv_step text run [arg]
  by_cases neg : v.toInt < 0
  · rw [ite_eq_right (by simpa using neg)]
    rv_step text run [arg]
    rv_step text run []
    rv_put code h text 104 (if v.toInt < 0 then -v else v)
      ((BitVec.zero_sub v).trans (ite_eq_left neg).symm)
    rv_step text run []
    exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩,
      show here + 1943408#64 = btcdRV64ByteTypeBase by decide, rfl, rfl⟩
  rw [ite_eq_left (by simpa using neg)]
  rv_step text run [arg]
  rv_put code h text 104 (if v.toInt < 0 then -v else v) (ite_eq_right neg).symm
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩,
    show here + 1943408#64 = btcdRV64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine writes the encoding of the number to its buffer. -/
theorem fills
    (h : Kept p H layout sp g depth I start first (saved (BitVec.ofInt 64 n) stk link) cost s.mem)
    (code : Linked p I start (here, btcdRV64PushInt))
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 s.mem)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i)) (run : Runs (here + 74) sp g s)
    (at_ : s.regs 10 = buf) (some' : n ≠ 0) (small : n.natAbs < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + 90) sp g u ∧
      Kept p H layout sp g depth I start first (saved (BitVec.ofInt 64 n) stk link) cost u.mem ∧
      u.regs 10 = stk ∧ Bytes ⟨buf, 9, encode n⟩ u.regs := by
  have look : Span p.readable sp 144 := by
    simpa [word] using h.frame.held.high (off := 0) (n := 144) h.frame.held.read
      (show 0 + 144 ≤ 144 by decide)
  have align : sp.toNat % 8 = 0 := h.frame.aligned
  have apart : DisjointRead buf 9 sp 144 := by
    simpa [word] using (own.frame h.frame (off := 0) (l := 144) (show 0 + 144 ≤ 144 by decide)).flip
  have magnitude : readLE s.mem (sp + 104) 8 = BitVec.ofNat 64 n.natAbs :=
    (h.holds _ (.head _)).trans (Spend.magnitude_word small)
  refine from_pc run.pc ?_
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, buf1, size1, len1, stored, writes⟩ :=
    PushNumber.fill (code.now h.frame) code.1 run.stack look align at_ magnitude
      (h.holds _ (.tail _ (.head _))) small some' own.write own.read apart
  dsimp only at pc1 sp1 g1 buf1 size1 len1 stored writes
  subst pc1
  have k := h.fill own free writes
  refine PushNumber.after path ?_
  obtain ⟨t, more, pc, sp2, g2, self, ptr, len, cap, mem⟩ :=
    PushNumber.takeSlice (code.now k.frame) code.1 sp1 look align buf1 size1 len1
      (k.holds _ (.tail _ (.tail _ (.head _))))
  refine ⟨t, more, ⟨pc, sp2, g2.trans (g1.trans run.thread)⟩, ?_, self, ptr, len, cap⟩
  rw [mem]
  exact k

/-- The words of the frame during the call of growslice. -/
abbrev spilled (link stk : Word) (x : Item) : Segwit.Fields :=
  [(96, 8, word x.cap), (112, 8, x.ptr), (88, 8, word x.bytes.length), (128, 8, stk), (0, 8, link)]

/-- With a full table PushInt asks growslice for a longer one. -/
theorem grows
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(128, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64PushInt)) (run : Runs (here + 90) sp g s)
    (at_ : s.regs 10 = stk) (r : Bytes x s.regs) (full : xs.length = slots)
    (small : slots < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (spilled link stk x) 0 m ∧
      Enters btcdRV64GrowSliceTrampolineBase (here + 126) sp g m u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  subst full at_
  obtain ⟨ptr, size, room⟩ := r
  have ex := code.1
  have h := b.stage.kept.rebase
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rw [ite_eq_right (full_array small)]
  rv_step text run [size]
  rv_put code h text 88 (word x.bytes.length) rfl
  rv_step text run [ptr]
  rv_put code h text 112 x.ptr rfl
  rv_step text run [room]
  rv_put code h text 96 (word x.cap) rfl
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 1905104#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call PushInt stores the new table in the header and loads the record again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled link stk x) cost s.mem)
    (code : Linked p I start (here, btcdRV64PushInt)) (quiet : Quiet p I start)
    (run : Runs (here + 126) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word k)
    (r12 : s.regs 12 = word cap) (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 s.mem)
    (lined : stk.toNat % 8 = 0) (mine : (stk, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 174) sp g u ∧
      (u.regs 10 = stk ∧ u.regs 11 = word k ∧ u.regs 9 = new) ∧ Bytes x u.regs ∧
      Stage p H layout rs sp g depth I start first [(128, 8, stk), (0, 8, link)] cost u.mem ∧
      GoSpent H sp [(stk, 24)] 0 s.mem u.mem ∧
      readLE u.mem stk 8 = new ∧ readLE u.mem (stk + 16) 8 = word cap ∧
        readLE u.mem (stk + 8) 8 = readLE s.mem (stk + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cover : ∃ r ∈ rs, Inside (stk, 24) r := ⟨_, mine, .refl _⟩
  rv_step text run [rv_known% h 128 8 stk, r12]
  refine ⟨h.load 128 (by decide) rfl, ?_⟩
  refine b.poke code header cover 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  have flag : here + BitVec.ofNat 64 8209584 = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [flag, Quiet.now quiet b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) cover 0 (BitVec.add_zero _).symm (by decide) lined
    fun m2 eq2 b e2 text => ?_
  have h := b.kept
  rv_step text 174 run [rv_known% h 88 8 (word x.bytes.length), rv_known% h 96 8 (word x.cap),
    rv_known% h 112 8 x.ptr]
  refine ⟨h.load 88 (by decide) rfl, h.load 96 (by decide) rfl, h.load 112 (by decide) rfl, ?_⟩
  subst eq1 eq2
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, r11, r10⟩, ⟨rfl, rfl, rfl⟩,
    b.forget (by simp), e1.trans e2, header_read _ _ _ _⟩

/-- PushInt pushes the bytes to a table with room and returns. -/
theorem appends
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(128, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64PushInt)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 174) sp g s)
    (row : s.regs 10 = stk ∧ s.regs 11 = word (xs.length + 1) ∧ s.regs 9 = main)
    (r : Bytes x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧
      StackStage p H layout rs sp g depth I start first stk main slots
        [(128, 8, stk), (0, 8, link)] cost (x :: xs) u.mem := by
  obtain ⟨ptr, size, room⟩ := r
  obtain ⟨r10, r11, r9⟩ := row
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_row code quiet text run b free main here 8209584 x ptr size room [r10, r11, r9]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, b⟩

/-- PushInt finds a free row, pushes the bytes and returns. -/
theorem ends
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(128, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64PushInt)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 90) sp g s) (at_ : s.regs 10 = stk)
    (r : Bytes x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧
      StackStage p H layout rs sp g depth I start first stk main slots
        [(128, 8, stk), (0, 8, link)] cost (x :: xs) u.mem := by
  subst at_
  obtain ⟨ptr, size, room⟩ := r
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8209584 x ptr size room []
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, b⟩

end BtcLean.Impl.ISA.RV64.Method.NumberPush
