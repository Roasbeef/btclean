import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.MethodAppend
import BtcLean.Impl.ISA.RV64.MethodMakes
import BtcLean.Impl.ISA.StackImages

/-!
  # The code of btcd's OP_EQUAL on RV64

  opcodeEqual removes two items, compares their bytes and pushes the answer. A
  true answer is a new object with the byte one, and a false answer is the nil
  slice.

  Checked claims:
  * Each part of the function between two calls arrives at the next call or at
    the return with the arguments, the frame and the stack that the proof of the
    whole function uses.
-/

namespace BtcLean.Impl.ISA.RV64.Method.EqualOp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64OpcodeEqualBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨120, 40⟩

/-- The words of the frame after the first pop: the address and the length of
the top item, the engine, its main stack and the return address. -/
abbrev saved (ptr vm link : Word) (len : Nat) : Fields :=
  [(104, 8, ptr), (80, 8, word len), (112, 8, vm + 288), (160, 8, vm), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link ptr src size : Word}
  {depth slots cost len : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The function opens its frame and calls nipN with the index zero. -/
theorem asks (h : Kept p H layout sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs here (sp + word 120) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(112, 8, vm + 288), (160, 8, vm), (0, 8, link)] 0
        m ∧
      Enters btcdRV64NipNBase (here + 64) sp g m u ∧ u.regs 10 = vm + 288 ∧ u.regs 11 = 0 := by
  subst at_
  have ex := code.1
  replace h := h.rebase
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 120 120 back
  rv_step text run []
  rv_put code h text 160 (s.regs 14) rfl
  rv_step text run []
  refine ⟨⟨by omega, read⟩, ?_⟩
  rv_put code h text 112 (s.regs 14 + 288) rfl
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The function saves the top item and calls nipN again. -/
theorem next (h : Kept p H layout sp g depth I start first
      [(112, 8, vm + 288), (160, 8, vm), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs (here + 64) sp g s)
    (r10 : s.regs 10 = ptr) (r11 : s.regs 11 = word len) (r13 : s.regs 13 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved ptr vm link len) 0 m ∧
      Enters btcdRV64NipNBase (here + 82) sp g m u ∧ u.regs 10 = vm + 288 ∧ u.regs 11 = 0 := by
  have ex := code.1
  have k := h.rebase
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r13]
  rw [ite_eq_right (by decide)]
  rv_step text run [r11]
  rv_put code k text 80 (word len) rfl
  rv_step text run [r10]
  rv_put code k text 104 ptr rfl
  have w112 := rv_known% k 112 8 (vm + 288)
  rv_step text run [w112]
  exact ⟨k.load 112 (by decide) rfl, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The function returns the error of the first pop. -/
theorem fails (k : Kept p H layout sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 64) sp g s) (bad : s.regs 13 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 13 := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_left (by simpa using bad)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The function returns the error of the second pop. -/
theorem refuses (k : Kept p H layout sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 82) sp g s) (bad : s.regs 13 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 13 := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_left (by simpa using bad)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- Items of different lengths differ. -/
theorem differ (k : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs (here + 82) sp g s)
    (r11 : s.regs 11 = size) (r13 : s.regs 13 = 0) (other : size ≠ word len) :
    CheckedArrives p s fun u => Runs (here + 108) sp g u ∧ u.regs 10 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have w80 := rv_known% k 80 8 (word len)
  refine from_pc run.pc ?_
  rv_step text run [r13]
  rw [ite_eq_right (by decide)]
  rv_step text run [w80, r11]
  refine ⟨k.load 80 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by simpa using other.symm)]
  rv_step text run []
  exact ⟨_, .refl, ⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩

/-- For items of the same length the function compares the bytes. -/
theorem compare (k : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs (here + 82) sp g s)
    (r10 : s.regs 10 = src) (r11 : s.regs 11 = word len) (r13 : s.regs 13 = 0) :
    CheckedArrives p s fun u =>
      Enters btcdRV64MemEqualTrampolineBase (here + 108) sp g s.mem u ∧
      u.regs 10 = ptr ∧ u.regs 11 = src ∧ u.regs 12 = word len := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have w80 := rv_known% k 80 8 (word len)
  have w104 := rv_known% k 104 8 ptr
  refine from_pc run.pc ?_
  rv_step text run [r13]
  rw [ite_eq_right (by decide)]
  rv_step text run [w80, r11]
  refine ⟨k.load 80 (by decide) rfl, ?_⟩
  rw [ite_eq_left (by simp)]
  rv_step text run [w104, r10]
  exact ⟨k.load 104 (by decide) rfl, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- For a true answer the function allocates one byte. -/
theorem truth (k : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs (here + 108) sp g s)
    (answer : s.regs 10 = 1) :
    CheckedArrives p s fun u =>
      Enters btcdRV64NewObjectTrampolineBase (here + 136) sp g s.mem u ∧
      u.regs 10 = GoType.one.base := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [answer]
  rw [ite_eq_left (by decide)]
  rv_step text run []
  exact ⟨_, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + (124#64 + (1970176 + -1916)) = btcdRV64TrueTypeBase by decide⟩

/-- For a false answer the function takes the nil slice. -/
theorem falsity (k : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs (here + 108) sp g s)
    (answer : s.regs 10 = 0) :
    CheckedArrives p s fun u => Runs (here + 144) sp g u ∧ u.regs 5 = 0 ∧ u.regs 10 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [answer]
  rw [ite_eq_right (by decide)]
  rv_step text run []
  exact ⟨_, .refl, ⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl, rfl⟩

/-- The function stores the byte one in the new object. -/
theorem mark (k : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual)) (run : Runs (here + 136) sp g s)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 10) 1 s.mem)
    (free : ∀ i < 1, ¬H.live first (s.regs 10 + word i)) :
    CheckedArrives p s fun u => Runs (here + 144) sp g u ∧ u.regs 5 = 1 ∧
      u.regs 10 = s.regs 10 ∧ Stored (s.regs 10) [1] u.mem ∧ H.live u.mem (s.regs 10) ∧
      Kept p H layout sp g depth I start first (saved ptr vm link len) cost u.mem := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have e0 : s.regs 10 + word 0 = s.regs 10 := BitVec.add_zero _
  have writes : Changes [(s.regs 10, 1)] s.mem (storeLE 1 s.mem (s.regs 10) 1) :=
    .store (off := 0) (.head _) (by decide) e0.symm _ _
  have next := k.fill own free writes
  have text' := code.now next.frame
  dsimp only at text'
  refine from_pc run.pc ?_
  rv_step text run []
  refine ⟨⟨by omega, own.write⟩, ?_⟩
  rv_step text' 144 run []
  have live : H.live s.mem (s.regs 10) := by
    simpa only [e0] using (own.safe.2 0 (by decide)).live
  refine ⟨_, .refl, ⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl, fun i lt => ?_,
    (own.spend writes).grown.live _ live, next⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
  simp [storeLE]

/-- The function pushes the answer and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots
      (saved ptr vm link len) cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpcodeEqual))
    (quiet : Quiet p I start) (even : link &&& ~~~1 = link) (run : Runs (here + 144) sp g s)
    (at_ : s.regs 10 = x.ptr) (size : s.regs 5 = word x.bytes.length)
    (room : s.regs 5 = word x.cap) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.regs 10 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots
        (saved ptr vm link len) cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w160 := rv_known% h 160 8 vm
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  have e16 : vm + 288 + 16 = vm + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [w160, limit, count, b.holds.table, next_count]
  refine ⟨h.load 160 (by decide) rfl, load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8190720 x at_ size room [e8]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, b⟩

end BtcLean.Impl.ISA.RV64.Method.EqualOp
