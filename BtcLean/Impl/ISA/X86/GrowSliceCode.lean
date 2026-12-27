import BtcLean.Impl.ISA.X86.GoPairs
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GrowCalls

/-!
  # The code of bytes.growSlice on x86-64

  The function copies a slice to a new array that has room for more bytes. The
  length of the new array is at least twice the old capacity.

  Checked claims:
  * Each block ends at the next call with the registers of that call, or at the
    return.
-/

namespace BtcLean.Impl.ISA.X86.GrowSlice

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64BufferGrowSliceBase

/-- The frame of the function and its four argument slots. -/
abbrev layout : Layout := ⟨144, 32⟩

variable {p : Permissions} {H : GoHeap} {sp g link src o : Word} {depth cost len cap n c new : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The return address, the old slice and the size of the request. -/
def asked (link src : Word) (len c : Nat) : Fields :=
  [(160, 8, word len), (152, 8, src), (56, 8, word c), (144, 8, link)]

/-- The function computes the length of the new array. -/
theorem sizes (h : Kept p H layout sp g depth I start first [(144, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (run : Runs here (sp + word 144) g s) (r0 : s.regs 0 = src)
    (r3 : s.regs 3 = word len) (r1 : s.regs 1 = word cap) (r7 : s.regs 7 = word n)
    (size : c = max (len + n) (2 * cap)) (small : c < 2 ^ 62) :
    CheckedArrives p s fun u => Runs (here + 107) sp g u ∧ u.flags = Flags.logic true (word c) ∧
      Kept p H layout sp g depth I start first [(144, 8, link)] cost u.mem ∧
      u.regs 0 = src ∧ u.regs 3 = word len ∧ u.regs 7 = word c := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code h text run 144 136 16 [(144, 8, link)]
  go_spill user code h text 152 8
  go_step text run []
  go_spill user code h text 128 8
  go_step text run []
  go_spill user code h text 47 1
  go_step text run []
  go_spill user code h text 88 8
  go_wipe user code h text run 96 104 []
  go_step text run []
  go_spill user code h text 128 8
  go_step text run []
  go_spill user code h text 47 1
  go_step text run [r3, r1, r7]
  have two : word cap + word cap = word (2 * cap) := by
    rw [word, word, Nat.two_mul, BitVec.ofNat_add]
  have sum : word n + word len = word (len + n) := by
    rw [word, word, word, Nat.add_comm, BitVec.ofNat_add]
  have order : (decide (BitVec.toInt (word n + word len) < (word cap + word cap).toInt) = true) ↔
      len + n < 2 * cap := by
    rw [two, sum, decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega
  have plus : ¬decide ((word c).toInt < 0) = true := by
    rw [decide_eq_true_eq, word_signed (by omega)]
    omega
  by_cases longer : len + n < 2 * cap
  · have same : word cap + word cap = word c := two.trans (congrArg word (by omega))
    rw [ite_eq_left (order.mpr longer), same]
    refine ⟨rfl, rfl, ?_⟩
    erw [ite_eq_right plus]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
      run.high⟩, rfl, h, r0, r3, rfl⟩
  have same : word n + word len = word c := sum.trans (congrArg word (by omega))
  rw [ite_eq_right (mt order.mp longer), same]
  refine ⟨rfl, rfl, ?_⟩
  erw [ite_eq_right plus]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
    run.high⟩, rfl, h, r0, r3, rfl⟩

/-- The function asks growslice for an array of bytes. -/
theorem enters (h : Kept p H layout sp g depth I start first [(144, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 107) sp g s)
    (flags : s.flags = Flags.logic true (word c)) (r0 : s.regs 0 = src)
    (r3 : s.regs 3 = word len) (r7 : s.regs 7 = word c) (some : 0 < c) (small : c < 2 ^ 62) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (asked link src len c) cost m ∧
      Enters btcdAMD64GrowSliceBase (here + 149) sp g m u ∧ u.regs 0 = 0 ∧
      (u.regs 3 = word c ∧ u.regs 1 = 0 ∧ u.regs 7 = word c) ∧
      u.regs 6 = btcdAMD64ByteTypeBase := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [flags]
  have off : ¬((if True then word c else ((word c).truncate 32).zeroExtend 64) == 0) = true := by
    simpa [word] using fun zero => by
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact absurd this (Nat.pos_iff_ne_zero.mp some)
  rw [ite_eq_right off]
  go_step text run [r7]
  go_put user code h text 56 8 (word c) rfl
  go_step text run [r0]
  go_put user code h text 152 8 src rfl
  go_step text run [r3]
  go_put user code h text 160 8 (word len) rfl
  go_step text run [r7]
  go_forget h (asked link src len c)
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, r7⟩,
    by change _ + _ = _; decide⟩

/-- The new array and its capacity. -/
def grown (link src o : Word) (len c new : Nat) : Fields :=
  (72, 8, word new) :: (80, 8, word c) :: (120, 8, o) :: asked link src len c

/-- The function clears the new array. -/
theorem wipes (h : Kept p H layout sp g depth I start first (asked link src len c) cost s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 149) sp g s) (r0 : s.regs 0 = o)
    (r3 : s.regs 3 = word c) (r1 : s.regs 1 = word new) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (grown link src o len c new) cost m ∧
      Enters btcdAMD64MemClearBase (here + 183) sp g m u ∧ u.regs 0 = o ∧
      u.regs 3 = word c := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_put user code h text 120 8 o rfl
  go_step text run [r3]
  go_put user code h text 80 8 (word c) rfl
  go_step text run [r1]
  go_put user code h text 72 8 (word new) rfl
  go_step text run [known% h 56 8 (word c), r3, r0]
  have zero : word c - word c = 0 := BitVec.sub_self _
  rw [zero, show o + 0 = o from BitVec.add_zero o]
  exact ⟨h.get user 56 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The function compares the addresses of the two arrays. -/
theorem compares (h : Kept p H layout sp g depth I start first (grown link src o len c new) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (run : Runs (here + 183) sp g s) (fits : len ≤ c) (small : c < 2 ^ 62) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ u.regs 1 = o ∧ u.regs 2 = word len ∧
      u.regs 6 = word new ∧ (src = o ∧ Runs (here + 278) sp g u ∨
        src ≠ o ∧ Runs (here + 234) sp g u ∧ u.regs 0 = src) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 152 8 src, known% h 160 8 (word len), known% h 120 8 o,
    known% h 80 8 (word c), known% h 72 8 (word new)]
  refine ⟨h.get user 152 8 (by decide), h.get user 160 8 (by decide), h.get user 120 8 (by decide),
    h.get user 80 8 (by decide), h.get user 72 8 (by decide), ?_⟩
  refine from_pc (a := here + 222#64) (by dsimp only; decide) ?_
  -- The jump after the comparison, for both ways to get the smaller length.
  have jump {r : Nat → Word} (r4 : r 4 = sp) (r14 : r 14 = g) (low : r 46 = 0) (high : r 47 = 0)
      (r0 : r 0 = src) (r1 : r 1 = o) (r2 : r 2 = word len) (r6 : r 6 = word new) :
      CheckedArrives p ⟨if (r 0 == r 1) = true then
          here + 229#64 + (3#64 + (2#64 + BitVec.ofInt 64 44)) else here + 229#64 + 5#64, r,
        Flags.compare true (r 0) (r 1), s.mem, s.fsBase⟩ fun u => u.mem = s.mem ∧ u.regs 1 = o ∧
          u.regs 2 = word len ∧ u.regs 6 = word new ∧ (src = o ∧ Runs (here + 278) sp g u ∨
            src ≠ o ∧ Runs (here + 234) sp g u ∧ u.regs 0 = src) := by
    by_cases same : src = o
    · rw [ite_eq_left (by simpa [r0, r1] using same)]
      exact ⟨by dsimp only; decide, _, .refl, rfl, r1, r2, r6, .inl ⟨same, by dsimp only; decide,
        r4, r14, low, high⟩⟩
    rw [ite_eq_right (by simpa [r0, r1] using same)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, r1, r2, r6, .inr ⟨same, ⟨by dsimp only; decide,
      r4, r14, low, high⟩, r0⟩⟩
  go_step text run []
  have order : (decide (BitVec.toInt (word len) < BitVec.toInt (word c)) = true) ↔ len < c := by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega
  by_cases less : len < c
  · rw [ite_eq_left (order.mpr less)]
    exact ⟨rfl, rfl, jump run.stack run.thread run.low run.high rfl rfl rfl rfl⟩
  rw [ite_eq_right (mt order.mp less)]
  exact ⟨rfl, rfl,
    jump run.stack run.thread run.low run.high rfl rfl (congrArg word (by omega)) rfl⟩

/-- The function copies the old bytes. -/
theorem copies (h : Kept p H layout sp g depth I start first (grown link src o len c new) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 234) sp g s) (r0 : s.regs 0 = src) (r1 : s.regs 1 = o)
    (r2 : s.regs 2 = word len) (r6 : s.regs 6 = word new) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        [(48, 8, word len), (112, 8, o), (64, 8, word new), (144, 8, link)] cost m ∧
      Enters btcdAMD64MemmoveBase (here + 263) sp g m u ∧ u.regs 0 = o ∧ u.regs 3 = src ∧
      u.regs 1 = word len := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r6]
  go_put user code h text 64 8 (word new) rfl
  go_step text run [r1]
  go_put user code h text 112 8 o rfl
  go_step text run [r2]
  go_put user code h text 48 8 (word len) rfl
  go_step text run [r0, r1, r2]
  go_forget h [(48, 8, word len), (112, 8, o), (64, 8, word new), (144, 8, link)]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The function loads the new slice after the copy. -/
theorem copied (h : Kept p H layout sp g depth I start first
      [(48, 8, word len), (112, 8, o), (64, 8, word new), (144, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (run : Runs (here + 263) sp g s) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 278) sp g u ∧ u.regs 1 = o ∧
      u.regs 2 = word len ∧ u.regs 6 = word new := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 278 run [known% h 112 8 o, known% h 48 8 (word len), known% h 64 8 (word new)]
  exact ⟨h.get user 112 8 (by decide), h.get user 48 8 (by decide), h.get user 64 8 (by decide),
    by dsimp only; decide, _, .refl, rfl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩

/-- The function saves its results and calls the deferred function. -/
theorem defers (h : Kept p H layout sp g depth I start first [(144, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 278) sp g s) (r1 : s.regs 1 = o)
    (r2 : s.regs 2 = word len) (r6 : s.regs 6 = word new) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        [(104, 8, word new), (96, 8, word len), (88, 8, o), (144, 8, link)] cost m ∧
      Enters btcdAMD64BufferGrowSliceDeferBase (here + 303) sp g m u := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r1]
  go_put user code h text 88 8 o rfl
  go_step text run [r2]
  go_put user code h text 96 8 (word len) rfl
  go_step text run [r6]
  go_put user code h text 104 8 (word new) rfl
  go_step text run []
  go_spill user code h text 47 1
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩⟩

/-- The function returns the new array, the old length and the new capacity. -/
theorem leaves (h : Kept p H layout sp g depth I start first
      [(104, 8, word new), (96, 8, word len), (88, 8, o), (144, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSlice)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 303) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 152) g u ∧ u.mem = s.mem ∧ u.regs 0 = o ∧
      u.regs 3 = word len ∧ u.regs 1 = word new := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 144#64) 8 = link := h.holds (144, 8, link) (by simp)
  refine from_pc run.pc ?_
  go_step text run [known% h 104 8 (word new), known% h 96 8 (word len), known% h 88 8 o, ret]
  exact ⟨h.get user 88 8 (by decide), h.get user 96 8 (by decide), h.get user 104 8 (by decide),
    h.get user 136 8 (by decide), h.get user 144 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.GrowSlice
