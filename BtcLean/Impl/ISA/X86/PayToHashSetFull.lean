import BtcLean.Impl.ISA.X86.GrowRows
import BtcLean.Impl.ISA.X86.PayToHashSet

/-!
  # The growth of the table in setStack on x86-64

  setStack appends the headers of an array to the stack. If the table of the
  stack is full, it asks growslice for a longer one.

  Checked claims:
  * With a full table, one pass of the loop saves the next header in the frame
    and calls growslice.
  * After the call it stores the address and the capacity of the new table in the
    stack, and it loads the header again.
  * It then appends the header to the table, also if the table is new.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Set

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash.Get (word_int header_put)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link stk src main new ptr len room vm : Word}
  {depth cost n i cap size : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {rs : List (Word × Nat)}

/-- The words of the frame during the call of growslice: the header and its index, and the words
that the routine saved before. -/
abbrev spilled (ptr len room : Word) (i : Nat) (l : Fields) : Fields :=
  (72, 8, len) :: (80, 8, room) :: (64, 8, word i) :: (88, 8, ptr) :: l

/-- A table of `i` rows has no room for one more. -/
theorem full_table (small : i < 2 ^ 31) : (word i).toNat < (word (i + 1)).toNat := by
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- With a full table the first half of a pass loads the header `i` of the array and turns to the
call of growslice. -/
theorem look (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (run : Runs (here + 75) sp g s)
    (r0 : s.regs 0 = word i) (r1 : s.regs 1 = word (i + (n + 1))) (r2 : s.regs 2 = stk)
    (r6 : s.regs 6 = src) (small : i + (n + 1) < 2 ^ 31)
    (table : UserSpan p.readable stk 8 ∧ readLE s.mem stk 8 = main)
    (count : UserSpan p.readable (stk + 8) 8 ∧ readLE s.mem (stk + 8) 8 = word i)
    (limit : UserSpan p.readable (stk + 16) 8 ∧ readLE s.mem (stk + 16) 8 = word i)
    (slot : Span p.readable (src + word (24 * i)) 24) :
    CheckedArrives p s fun u => Runs (here + 121) sp g u ∧
      (u.regs 0 = word i ∧ u.regs 9 = word i ∧ u.regs 3 = word (i + 1) ∧ u.regs 12 = main ∧
        u.regs 10 = readLE s.mem (src + word (24 * i)) 8 ∧
        u.regs 11 = readLE s.mem (src + word (24 * i) + 8) 8 ∧
        u.regs 8 = readLE s.mem (src + word (24 * i) + 16) 8) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 121 run [r0, r1, r2, r6]
  rw [word_int (by omega), word_int (by omega), ite_eq_right (by simp)]
  go_step text 121 run [r0, r1, r2, r6, table.2, limit.2, count.2, next_length, slot_index]
  have part (off : Nat) (le : off + 8 ≤ 24) := (user.read slot).field off 8 le
  refine ⟨limit.1, count.1, by simpa using part 0 (by decide), ?_, ?_, table.1, ?_⟩
  · rw [← BitVec.add_assoc]
    exact part 8 (by decide)
  · rw [← BitVec.add_assoc]
    exact part 16 (by decide)
  rw [ite_eq_right (by simpa using full_table (by omega))]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨r0, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl⟩ <;>
    simp [put]

/-- The routine saves the header and its index and calls growslice. -/
theorem asks (h : Kept p H layout sp g depth I start first (saved stk src link n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 121) sp g s)
    (r0 : s.regs 0 = word i) (r9 : s.regs 9 = word i) (r3 : s.regs 3 = word (i + 1))
    (r12 : s.regs 12 = main) (r10 : s.regs 10 = ptr) (r11 : s.regs 11 = len)
    (r8 : s.regs 8 = room) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        (spilled ptr len room i (saved stk src link n)) cost m ∧
      Enters btcdAMD64GrowSliceBase (here + 165) sp g m u ∧ u.regs 0 = main ∧
      (u.regs 3 = word (i + 1) ∧ u.regs 1 = word i ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r10]
  go_put user code k text 88 8 (ptr) rfl
  go_step text run [r0]
  go_put user code k text 64 8 (word i) rfl
  go_step text run [r8]
  go_put user code k text 80 8 (room) rfl
  go_step text run [r11]
  go_put user code k text 72 8 (len) rfl
  go_step text run [r12, r9, r3]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨r3, rfl, rfl⟩,
    show here + 2308576#64 = GoElement.bytes.base by decide⟩

/-- After the call the routine stores the new table in the stack and loads the header again. -/
theorem renews
    (b : Stage p H layout rs sp g depth I start first (spilled ptr len room i (saved (vm + 288) src
      link n)) cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (run : Runs (here + 165) sp g s)
    (r0 : s.regs 0 = new) (r3 : s.regs 3 = word (i + 1)) (r1 : s.regs 1 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (mine : (vm + 288, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 237) sp g u ∧
      (u.regs 0 = word i ∧ u.regs 1 = word n ∧ u.regs 2 = vm + 288 ∧ u.regs 6 = src) ∧
      (u.regs 3 = word (i + 1) ∧ u.regs 12 = new ∧ u.regs 10 = ptr ∧ u.regs 11 = len ∧
        u.regs 8 = room) ∧
      Stage p H layout rs sp g depth I start first (saved (vm + 288) src link n) cost u.mem ∧
      (readLE u.mem (vm + 288) 8 = new ∧ readLE u.mem (vm + 304) 8 = word cap ∧
        readLE u.mem (vm + 296) 8 = readLE s.mem (vm + 296) 8) ∧
      GoEffect p writerAssert H sp [(vm + 288, 24)] 0 s.mem u.mem := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 237 run [known% k 112 8 (vm + 288), r1]
  refine ⟨k.get user 112 8 (by decide), ?_⟩
  refine b.store user code header mine 16 8 rfl (by decide) fun m1 eq1 b e1 text => ?_
  have quiet : readLE m1 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text 237 run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 237 run [r0]
  refine b.store user code (header.after e1.grown) mine 0 8 (BitVec.add_zero _).symm (by decide)
    fun m2 eq2 b e2 text => ?_
  have k := b.kept
  go_step text 237 run [known% k 128 8 (word n), known% k 120 8 src, known% k 80 8 room,
    known% k 88 8 ptr, known% k 72 8 len, known% k 64 8 (word i)]
  refine ⟨k.get user 128 8 (by decide), k.get user 120 8 (by decide), k.get user 80 8 (by decide),
    k.get user 88 8 (by decide), k.get user 72 8 (by decide), k.get user 64 8 (by decide), ?_⟩
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + 16 = vm + 304 := BitVec.add_assoc _ _ _
  rw [high] at eq1
  subst eq1 eq2
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨r3, r0, rfl, rfl, rfl⟩,
    b.forget fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem))),
    ⟨Scan.read_eight _ _ _, ?_, ?_⟩,
    e1.trans e2⟩
  · exact ((DisjointRead.atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)).read_store _ _).trans
      (Scan.read_eight _ _ _)
  · exact ((DisjointRead.atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)).read_store _ _).trans
      ((DisjointRead.atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)).read_store _ _)

/-- The second half of a pass appends the header to the table, also if the table is new. -/
theorem appends {k : Word}
    (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (run : Runs (here + 237) sp g s)
    (r0 : s.regs 0 = word i) (r1 : s.regs 1 = k) (r2 : s.regs 2 = vm + 288)
    (r6 : s.regs 6 = src) (r3 : s.regs 3 = word (i + 1)) (r12 : s.regs 12 = main)
    (r10 : s.regs 10 = ptr) (r11 : s.regs 11 = len) (r8 : s.regs 8 = room)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (mine : (vm + 288, 24) ∈ rs)
    (table : GoOwned p H ⟨sp, depth, layout.top⟩ I main size s.mem) (wide : 24 * i + 24 ≤ size)
    (place : (∀ x, x < size → ¬H.live first (main + word x)) ∨ (main, size) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 75) sp g u ∧
      (u.regs 0 = word (i + 1) ∧ u.regs 1 = k ∧ u.regs 2 = vm + 288 ∧ u.regs 6 = src) ∧
      Stage p H layout rs sp g depth I start first l cost u.mem ∧
      ∃ m, m = storeLE 8 s.mem (vm + 296) (word (i + 1)) ∧
        SliceAt u.mem (main + word (24 * i)) ptr len room ∧
        Changes [(main + word (24 * i), 24)] m u.mem ∧ H.Grown 0 s.mem u.mem := by
  have ex := code.1
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 75 run [r2, r3, low]
  refine b.store user code header mine 8 8 low.symm (by decide) fun m1 eq1 b e1 text => ?_
  have target := table.after e1.grown
  go_step text 75 run [r3, r11, r12, top_slot i, ← BitVec.add_assoc]
  refine b.put user code target place (24 * i + 8) 8 (shift i 8) (by omega) fun m2 eq2 b e2 text
    => ?_
  go_step text 75 run [r8, r12, top_slot i, ← BitVec.add_assoc]
  refine b.put user code (target.after e2.grown) place (24 * i + 16) 8 (shift i 16) (by omega)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text 75 run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 75 run [r10, r12, top_slot i, ← BitVec.add_assoc]
  refine b.put user code (target.after (e2.trans e3).grown) place (24 * i) 8 rfl (by omega)
    fun m4 eq4 b e4 text => ?_
  go_step text 75 run [r0, r1, r2, next_length]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, r1, r2, r6⟩, b, m1, eq1, header_put eq2 eq3 eq4, ?_,
    e1.grown.trans ((e2.trans e3).trans e4).grown⟩
  subst eq2 eq3 eq4
  have here : (main + word (24 * i), 24) ∈ [(main + word (24 * i), 24)] := .head _
  exact (Changes.store (off := 8) here (by decide) rfl _ _).trans
    ((Changes.store (off := 16) here (by decide) rfl _ _).trans
      (.store (off := 0) here (by decide) (BitVec.add_zero _).symm _ _))

end BtcLean.Impl.ISA.X86.PayToHash.Set
