import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.X86.PayToHashGet

/-!
  # The parts of setStack on x86-64

  Checked claims:
  * The routine asks DropN to empty the stack.
  * One pass of the loop appends one header of the given array. The table of
    the stack has room for it.
  * After the last header the routine returns.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Set

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)
open BtcLean.Impl.ISA.X86.PayToHash.Get (word_int header_put)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64SetStackBase

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨104, 32⟩

/-- The words of the frame: the stack, the array and the return address. -/
abbrev saved (stk src link : Word) (k : Nat) : Fields :=
  [(128, 8, word k), (120, 8, src), (112, 8, stk), (104, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link stk src vm main : Word}
  {depth cost n i cap size : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {rs : List (Word × Nat)}

/-- The place of the write barrier flag. -/
theorem barrier : here + 8691664#64 = btcdAMD64Barrier := by decide

/-- The address of the header `i` in an array, as the machine adds it up. -/
theorem slot_index (i : Nat) : (word i + word i <<< 1) <<< 3 = word (24 * i) := by
  simp only [word]
  bv_omega

/-- A field of the slot `i` is a field of the array. -/
theorem shift (i off : Nat) :
    main + word (24 * i) + BitVec.ofNat 64 off = main + word (24 * i + off) := by
  rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]

/-- The table has room for the next header. -/
theorem fits (free : i < cap) (small : cap < 2 ^ 31) :
    ¬(word cap).toNat < (word (i + 1)).toNat := by
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The routine asks for an empty stack. -/
theorem enter (h : Kept p H layout sp g depth I start first [(104, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 104) g s) (r0 : s.regs 0 = stk) (r3 : s.regs 3 = src)
    (r1 : s.regs 1 = word n) (source : Source p H ⟨sp, depth, layout.top⟩ first (stk + 8) 8) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved stk src link n) 0 m ∧
      Enters btcdAMD64DropNBase (here + 45) sp g m u ∧ u.regs 0 = stk ∧
      u.regs 3 = readLE first (stk + 8) 8 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 104 96 [(104, 8, link)]
  go_put user code k text 112 8 (stk) r0
  go_step text run [r0, r1, r3]
  go_put user code k text 120 8 (src) rfl
  go_step text run [r0, r1, r3]
  go_put user code k text 128 8 (word n) rfl
  go_step text run [r0, r1, r3, k.word source]
  refine ⟨user.read source.1, ?_⟩
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, rfl⟩

/-- After the call the loop starts at the first header. -/
theorem begin (h : Kept p H layout sp g depth I start first (saved stk src link n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (run : Runs (here + 45) sp g s) :
    CheckedArrives p s fun u => Runs (here + 75) sp g u ∧
      (u.regs 0 = word 0 ∧ u.regs 1 = word n ∧ u.regs 2 = stk ∧ u.regs 6 = src) ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 75 run [known% k 128 8 (word n), known% k 112 8 (stk), known% k 120 8 (src)]
  exact ⟨k.get user 128 8 (by decide), k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The first half of a pass loads the header `i` of the array. -/
theorem load (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (run : Runs (here + 75) sp g s)
    (r0 : s.regs 0 = word i) (r1 : s.regs 1 = word (i + (n + 1))) (r2 : s.regs 2 = vm + 288)
    (r6 : s.regs 6 = src) (small : i + (n + 1) < 2 ^ 31)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem vm main 0 cap) (free : i < cap)
    (count : readLE s.mem (vm + 296) 8 = word i)
    (slot : Source p H ⟨sp, depth, layout.top⟩ s.mem (src + word (24 * i)) 24) :
    CheckedArrives p s fun u => Runs (here + 237) sp g u ∧
      (u.regs 0 = word i ∧ u.regs 1 = word (i + (n + 1)) ∧ u.regs 2 = vm + 288 ∧
        u.regs 6 = src) ∧
      (u.regs 3 = word (i + 1) ∧ u.regs 12 = main ∧
        u.regs 10 = readLE s.mem (src + word (24 * i)) 8 ∧
        u.regs 11 = readLE s.mem (src + word (24 * i) + 8) 8 ∧
        u.regs 8 = readLE s.mem (src + word (24 * i) + 16) 8) ∧ u.mem = s.mem := by
  have ex := code.1
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + 16 = vm + 304 := BitVec.add_assoc _ _ _
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 237 run [r0, r1, r2, r6]
  rw [word_int (by omega), word_int (by omega), ite_eq_right (by simp)]
  go_step text 237 run [r0, r1, r2, r6, items.table.2, low, high, items.limit.2, count,
    next_length, slot_index]
  have part (off : Nat) (le : off + 8 ≤ 24) := (user.read slot.1).field off 8 le
  refine ⟨user.read items.limit.1.1, user.read items.count.read, by simpa using part 0 (by decide),
    ?_, ?_, user.read items.table.1.1, ?_⟩
  · rw [← BitVec.add_assoc]
    exact part 8 (by decide)
  · rw [← BitVec.add_assoc]
    exact part 16 (by decide)
  rw [ite_eq_left (by simpa using fits free items.small)]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨r0, r1, r2, r6⟩, ⟨rfl, rfl, rfl, ?_, ?_⟩, rfl⟩ <;>
    simp [put, BitVec.add_assoc]

/-- The second half of a pass appends the header to the stack. -/
theorem append {ptr len room k : Word}
    (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (run : Runs (here + 237) sp g s)
    (r0 : s.regs 0 = word i) (r1 : s.regs 1 = k) (r2 : s.regs 2 = vm + 288)
    (r6 : s.regs 6 = src) (r3 : s.regs 3 = word (i + 1)) (r12 : s.regs 12 = main)
    (r10 : s.regs 10 = ptr) (r11 : s.regs 11 = len) (r8 : s.regs 8 = room)
    (length : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 296) 8 s.mem)
    (table : GoOwned p H ⟨sp, depth, layout.top⟩ I main size s.mem) (wide : 24 * i + 24 ≤ size)
    (apart : DisjointRead (vm + 296) 8 main size) (mine : (vm + 296, 8) ∈ rs ∧ (main, size) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 75) sp g u ∧
      (u.regs 0 = word (i + 1) ∧ u.regs 1 = k ∧ u.regs 2 = vm + 288 ∧ u.regs 6 = src) ∧
      Stage p H layout rs sp g depth I start first l cost u.mem ∧
      readLE u.mem (vm + 296) 8 = word (i + 1) ∧
      SliceAt u.mem (main + word (24 * i)) ptr len room ∧
      Changes [(vm + 296, 8), (main + word (24 * i), 24)] s.mem u.mem := by
  have ex := code.1
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 75 run [r2, r3, low]
  refine b.store user code length mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have target := table.after e1.grown
  go_step text 75 run [r3, r11, r12, top_slot i, ← BitVec.add_assoc]
  refine b.store user code target mine.2 (24 * i + 8) 8 (shift i 8) (by omega) fun m2 eq2 b e2 text
    => ?_
  go_step text 75 run [r8, r12, top_slot i, ← BitVec.add_assoc]
  refine b.store user code (target.after e2.grown) mine.2 (24 * i + 16) 8 (shift i 16) (by omega)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text 75 run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 75 run [r10, r12, top_slot i, ← BitVec.add_assoc]
  refine b.store user code (target.after (e2.trans e3).grown) mine.2 (24 * i) 8 rfl (by omega)
    fun m4 eq4 b e4 text => ?_
  go_step text 75 run [r0, r1, r2, next_length]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, r1, r2, r6⟩, b, ?_, header_put eq2 eq3 eq4, ?_⟩
  · have still := ((e2.trans e3).trans e4).read (length.after e1.grown).safe
      (.single apart.flip)
    exact still.trans (by rw [eq1]; exact Scan.read_eight _ _ _)
  subst eq1 eq2 eq3 eq4
  have here : (main + word (24 * i), 24) ∈
      [(vm + 296, 8), (main + word (24 * i), 24)] := .tail _ (.head _)
  exact ((Changes.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _).trans
    (.store (off := 8) here (by decide) rfl _ _)).trans
    ((Changes.store (off := 16) here (by decide) rfl _ _).trans
      (.store (off := 0) here (by decide) (BitVec.add_zero _).symm _ _))

/-- After the last header the routine returns. -/
theorem done (h : Kept p H layout sp g depth I start first l cost s.mem)
    (known : (104, 8, link) ∈ l)
    (code : Linked p I start (here, btcdAMD64SetStack)) (user : Canonical p)
    (run : Runs (here + 75) sp g s) (r0 : s.regs 0 = word n) (r1 : s.regs 1 = word n)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 112) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have back : readLE s.mem (sp + 104#64) 8 = link := k.holds (104, 8, link) known
  go_step text run [r0, r1]
  rw [ite_eq_left (by simp)]
  go_step text run [back]
  exact ⟨k.get user 96 8 (by decide), k.get user 104 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.PayToHash.Set
