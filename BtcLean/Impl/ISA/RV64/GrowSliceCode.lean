import BtcLean.Impl.ISA.RV64.GrowCalls

/-!
  # The code of bytes.growSlice on RV64

  The function copies a slice to a new array that has room for more bytes. The
  length of the new array is at least twice the old capacity.

  Checked claims:
  * Each block ends at the next call with the registers of that call, or at the
    return.
-/

namespace BtcLean.Impl.ISA.RV64.GrowSlice

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64BufferGrowSliceBase

/-- The frame of the function and its four argument slots. -/
abbrev layout : Layout := ⟨144, 32⟩

variable {p : Permissions} {H : GoHeap} {sp g link src o : Word} {depth cost len cap n c new : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The return address, the old slice and the size of the request. -/
def asked (link src : Word) (len c : Nat) : Fields :=
  [(160, 8, word len), (152, 8, src), (64, 8, word c), (0, 8, link)]

/-- The function computes the length of the new array. -/
theorem sizes (b : On [] cost s.mem) (code : Linked p I start (here, btcdRV64BufferGrowSlice))
    (run : Runs here (sp + word 144) g s) (back : s.regs 1 = link) (r10 : s.regs 10 = src)
    (r11 : s.regs 11 = word len) (r12 : s.regs 12 = word cap) (r13 : s.regs 13 = word n)
    (size : c = max (len + n) (2 * cap)) (small : c < 2 ^ 62) :
    CheckedArrives p s fun u => Runs (here + 88) sp g u ∧ On [(0, 8, link)] cost u.mem ∧
      u.regs 10 = src ∧ u.regs 11 = word len ∧ u.regs 6 = word c := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 144 128 back
  rv_step text run []
  desk_lose code b text 152 8
  rv_step text run []
  desk_lose code b text 136 8
  rv_step text run []
  desk_lose code b text 55 1
  rv_step text run []
  desk_lose code b text 96 8
  rv_step text run []
  desk_lose code b text 104 8
  rv_step text run []
  desk_lose code b text 112 8
  rv_step text run []
  desk_lose code b text 136 8
  rv_step text run []
  desk_lose code b text 55 1
  rv_step text run [r11, r12, r13]
  have two : word cap <<< 1 = word (2 * cap) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm 2]
    exact Nat.mod_mul_mod ..
  have sum : word len + word n = word (len + n) := (BitVec.ofNat_add ..).symm
  have order : (decide (BitVec.toInt (word len + word n) < (word cap <<< 1).toInt) = true) ↔
      len + n < 2 * cap := by
    rw [two, sum, decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega
  by_cases longer : len + n < 2 * cap
  · rw [ite_eq_left (order.mpr longer)]
    exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, b, r10, r11, two.trans (congrArg word (by omega))⟩
  rw [ite_eq_right (mt order.mp longer)]
  refine from_pc (a := here + 86#64) rfl ?_
  rv_step text 88 run []
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, b, r10, r11, sum.trans (congrArg word (by omega))⟩

/-- The function asks growslice for an array of bytes. -/
theorem enters (b : On [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (run : Runs (here + 88) sp g s)
    (r10 : s.regs 10 = src) (r11 : s.regs 11 = word len) (r6 : s.regs 6 = word c) (some : 0 < c)
    (small : c < 2 ^ 62) :
    CheckedArrives p s fun u => On (asked link src len c) cost u.mem ∧
      Enters btcdRV64GrowSliceBase (here + 122) sp g u.mem u ∧ u.regs 10 = 0 ∧
      (u.regs 11 = word c ∧ u.regs 12 = 0 ∧ u.regs 13 = word c) ∧
      u.regs 14 = btcdRV64ByteTypeBase := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r6]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word_signed (by omega)]
    exact not_lt.mpr (Int.natCast_nonneg c))]
  refine from_pc (a := here + 92#64) rfl ?_
  rv_step text run [r6]
  have off : ¬(word c == 0) = true := by
    simpa [word] using fun zero => by
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact absurd this (Nat.pos_iff_ne_zero.mp some)
  rw [ite_eq_right off]
  refine from_pc (a := here + 96#64) rfl ?_
  rv_step text run [r6]
  desk_put code b text 64 (word c) rfl
  rv_step text run [r10]
  desk_put code b text 152 src rfl
  rv_step text run [r11]
  desk_put code b text 160 (word len) rfl
  rv_step text run [r6]
  desk_forget b (asked link src len c)
  exact ⟨_, .refl, b, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl,
    ⟨rfl, rfl, rfl⟩, by change _ + _ = _; decide⟩

/-- The new array and its capacity. -/
def grown (link src o : Word) (len c new : Nat) : Fields :=
  (80, 8, word new) :: (88, 8, word c) :: (128, 8, o) :: asked link src len c

/-- The function clears the new array. -/
theorem wipes (b : On (asked link src len c) cost s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (run : Runs (here + 122) sp g s)
    (r10 : s.regs 10 = o) (r11 : s.regs 11 = word c) (r12 : s.regs 12 = word new) :
    CheckedArrives p s fun u => On (grown link src o len c new) cost u.mem ∧
      Enters btcdRV64MemClearBase (here + 142) sp g u.mem u ∧ u.regs 10 = o ∧
      u.regs 11 = word c := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  desk_put code b text 128 o rfl
  rv_step text run [r11]
  desk_put code b text 88 (word c) rfl
  rv_step text run [r12]
  desk_put code b text 80 (word new) rfl
  have zero : word c - word c = 0 := BitVec.sub_self _
  rv_step text run [slot% b 64 8 (word c), r10, r11, zero]
  exact ⟨b.kept.get 64 8 (by decide) rfl (by decide) (by decide), _, .refl, b,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The function compares the addresses of the two arrays. -/
theorem compares (b : On (grown link src o len c new) cost s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (run : Runs (here + 142) sp g s)
    (fits : len ≤ c) (small : c < 2 ^ 62) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ u.regs 5 = o ∧ u.regs 11 = word len ∧
      u.regs 7 = word new ∧ (src = o ∧ Runs (here + 194) sp g u ∨
        src ≠ o ∧ Runs (here + 172) sp g u ∧ u.regs 10 = src) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [slot% b 152 8 src, slot% b 160 8 (word len), slot% b 128 8 o,
    slot% b 88 8 (word c), slot% b 80 8 (word new)]
  refine ⟨b.kept.load 152 (by decide) rfl, b.kept.load 160 (by decide) rfl,
    b.kept.load 128 (by decide) rfl, b.kept.load 88 (by decide) rfl,
    b.kept.load 80 (by decide) rfl, ?_⟩
  -- The jump after the comparison, for both ways to get the smaller length.
  have jump {r : Nat → Word} (r2 : r 2 = sp) (r27 : r 27 = g) (r10 : r 10 = src) (r5 : r 5 = o)
      (r11 : r 11 = word len) (r7 : r 7 = word new) :
      CheckedArrives p ⟨here + 168#64, r, s.mem⟩ fun u => u.mem = s.mem ∧ u.regs 5 = o ∧
        u.regs 11 = word len ∧ u.regs 7 = word new ∧ (src = o ∧ Runs (here + 194) sp g u ∨
          src ≠ o ∧ Runs (here + 172) sp g u ∧ u.regs 10 = src) := by
    have run : Runs (here + 168#64) sp g ⟨here + 168#64, r, s.mem⟩ := ⟨rfl, r2, r27⟩
    rv_step text run [r5, r10]
    by_cases same : src = o
    · rw [ite_eq_left (by simpa using same.symm)]
      exact ⟨_, .refl, rfl, r5, r11, r7, .inl ⟨same, rfl, r2, r27⟩⟩
    rw [ite_eq_right (by simpa using Ne.symm same)]
    exact ⟨_, .refl, rfl, r5, r11, r7, .inr ⟨same, ⟨rfl, r2, r27⟩, r10⟩⟩
  rv_step text run []
  have order : (decide (BitVec.toInt (word len) < BitVec.toInt (word c)) = true) ↔ len < c := by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega
  by_cases less : len < c
  · rw [ite_eq_left (order.mpr less)]
    exact jump run.stack run.thread rfl rfl rfl rfl
  rw [ite_eq_right (mt order.mp less)]
  refine from_pc (a := here + 166#64) rfl ?_
  rv_step text 168 run []
  exact jump run.stack run.thread rfl rfl (congrArg word (by omega)) rfl

/-- The function copies the old bytes. -/
theorem copies (b : On (grown link src o len c new) cost s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (run : Runs (here + 172) sp g s)
    (r10 : s.regs 10 = src) (r5 : s.regs 5 = o) (r11 : s.regs 11 = word len)
    (r7 : s.regs 7 = word new) :
    CheckedArrives p s fun u =>
      On [(56, 8, word len), (120, 8, o), (72, 8, word new), (0, 8, link)] cost u.mem ∧
      Enters btcdRV64MemmoveBase (here + 188) sp g u.mem u ∧ u.regs 10 = o ∧ u.regs 11 = src ∧
      u.regs 12 = word len := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r7]
  desk_put code b text 72 (word new) rfl
  rv_step text run [r5]
  desk_put code b text 120 o rfl
  rv_step text run [r11]
  desk_put code b text 56 (word len) rfl
  rv_step text run [r10, r5, r11]
  desk_forget b [(56, 8, word len), (120, 8, o), (72, 8, word new), (0, 8, link)]
  exact ⟨_, .refl, b, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The function loads the new slice after the copy. -/
theorem copied (b : On [(56, 8, word len), (120, 8, o), (72, 8, word new), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (run : Runs (here + 188) sp g s) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 194) sp g u ∧ u.regs 5 = o ∧
      u.regs 11 = word len ∧ u.regs 7 = word new := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 194 run [slot% b 120 8 o, slot% b 56 8 (word len), slot% b 72 8 (word new)]
  exact ⟨b.kept.load 120 (by decide) rfl, b.kept.load 72 (by decide) rfl,
    b.kept.load 56 (by decide) rfl, _, .refl, rfl, ⟨by dsimp only; decide, run.stack, run.thread⟩,
    rfl, rfl, rfl⟩

/-- The function saves its results and calls the deferred function. -/
theorem defers (b : On [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (run : Runs (here + 194) sp g s)
    (r5 : s.regs 5 = o) (r11 : s.regs 11 = word len) (r7 : s.regs 7 = word new) :
    CheckedArrives p s fun u =>
      On [(112, 8, word new), (104, 8, word len), (96, 8, o), (0, 8, link)] cost u.mem ∧
      Enters btcdRV64BufferGrowSliceDeferBase (here + 208) sp g u.mem u := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r5]
  desk_put code b text 96 o rfl
  rv_step text run [r11]
  desk_put code b text 104 (word len) rfl
  rv_step text run [r7]
  desk_put code b text 112 (word new) rfl
  rv_step text run []
  desk_lose code b text 55 1
  rv_step text run []
  exact ⟨_, .refl, b, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩⟩

/-- The function returns the new array, the old length and the new capacity. -/
theorem leaves (b : On [(112, 8, word new), (104, 8, word len), (96, 8, o), (0, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSlice)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 208) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.mem = s.mem ∧ u.regs 10 = o ∧
      u.regs 11 = word len ∧ u.regs 12 = word new := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨saved, access⟩ := b.kept.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [slot% b 112 8 (word new), slot% b 104 8 (word len), slot% b 96 8 o, saved,
    even]
  exact ⟨b.kept.load 96 (by decide) rfl, b.kept.load 104 (by decide) rfl,
    b.kept.load 112 (by decide) rfl, access, ⟨rfl, rfl, run.thread⟩, trivial, trivial, trivial,
    trivial⟩

end BtcLean.Impl.ISA.RV64.GrowSlice
