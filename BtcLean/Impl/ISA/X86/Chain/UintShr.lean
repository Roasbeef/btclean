import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Limbs
import BtcLean.Impl.ISA.Symbolic.Shift
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The right shift of 256-bit numbers in Core on x86-64

  The function copies the number to its frame and clears it. For each word of
  the copy it adds the two halves to the words where they belong.

  Checked claims:
  * `leads_uintShr`: the function divides the number at RDI by two to the power
    of its second argument.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {i k : Nat}

/-- The distance `i - k` in a register of 32 bits. -/
private def gap32 (i k : Nat) : BitVec 32 := (BitVec.ofNat 64 i - BitVec.ofNat 64 k).setWidth 32

private theorem gap32_nat (hi : i < 2 ^ 30) (hk : k < 2 ^ 30) :
    (gap32 i k).toNat = (2 ^ 32 - k + i) % 2 ^ 32 := by
  rw [gap32, BitVec.toNat_setWidth, BitVec.toNat_sub, toNat_small (by omega),
    toNat_small (by omega)]
  omega

private theorem gap32_pos (hi : i < 2 ^ 30) (hk : k < 2 ^ 30) : 0 < (gap32 i k).toInt ↔ k < i := by
  rw [BitVec.toInt_eq_toNat_cond, gap32_nat hi hk]
  split_ifs <;> omega

private theorem gap32_zero (hi : i < 2 ^ 30) (hk : k < 2 ^ 30) : gap32 i k = 0#32 ↔ i = k := by
  rw [← BitVec.toNat_inj, gap32_nat hi hk, BitVec.toNat_ofNat]
  omega

private theorem gap32_next (hi : i + 1 < 2 ^ 30) (hk : k < 2 ^ 30) :
    gap32 i k + 1#32 = gap32 (i + 1) k := by
  rw [← BitVec.toNat_inj, BitVec.toNat_add, gap32_nat (by omega) hk, gap32_nat hi hk,
    BitVec.toNat_ofNat]
  omega

private theorem words_lt (x : BitVec 32) : x.toNat / 32 < 2 ^ 27 := by
  have := x.isLt
  omega

private theorem word_count (x : BitVec 32) : x >>> 5 = BitVec.ofNat 32 (x.toNat / 32) := by
  have := words_lt x
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small32 (by omega)]

private theorem negated (hk : k < 2 ^ 27) : -BitVec.ofNat 32 k = gap32 0 k := by
  rw [← BitVec.toNat_inj, gap32_nat (by decide) (by omega), BitVec.toNat_neg,
    toNat_small32 (by omega)]
  omega

private theorem inverted (hk : k < 2 ^ 27) : ~~~BitVec.ofNat 32 k = gap32 0 (k + 1) := by
  rw [← BitVec.toNat_inj, gap32_nat (by decide) (by omega), BitVec.toNat_not,
    toNat_small32 (by omega)]
  omega

private theorem minus_four (a : Word) : 0#64 - (a + 4#64) = 0#64 - a + 18446744073709551612#64 := by
  bv_omega

private theorem mask (x : BitVec 32) : (x &&& 31#32).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

/-- The remaining bits. -/
private theorem bit_count (x : BitVec 32) :
    (x &&& 31#32).setWidth 64 = BitVec.ofNat 64 (x.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat, mask, BitVec.toNat_ofNat]
  omega

/-- The bits that move to the previous word. -/
private theorem bits_before (x : BitVec 32) :
    (32#32 - (x &&& 31#32)).setWidth 64 = BitVec.ofNat 64 (32 - x.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat, BitVec.toNat_sub, mask, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The registers and the frame of the loop when it handles word `i`. -/
private structure Held (fs : Word) (r : Nat → Word) (m : Memory) (v : Nat → BitVec 32)
    (k t i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  u0 : u 0 = r 4 - 72#64 + BitVec.ofNat 64 (4 * i)
  u2 : u 2 = r 7 + (BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * k))
  u3 : u 3 = BitVec.ofNat 64 (32 - t)
  u4 : u 4 = r 4 - 72#64
  u6 : u 6 = BitVec.ofNat 64 t
  u7 : u 7 = (gap32 i k).setWidth 64
  u8 : u 8 = r 7 + (BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * k) - 4#64)
  u10 : u 10 = r 7
  u11 : u 11 = r 4 - 40#64
  kept : Keeps [5, 12, 13, 15, 48] u r
  s14 : readLE heap (r 4 - 8#64) 8 = r 14
  s3 : readLE heap (r 4 - 16#64) 8 = r 3
  sg : readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 7, 32), (r 4 - 72#64, 72)] m heap
  src : ∀ j < 8, readLE heap (r 4 - 72#64 + BitVec.ofNat 64 (4 * j)) 4 = (v j).setWidth 64

/-- Write the 32-bit operations on small numbers as operations on the numbers. -/
local macro "small" : tactic => `(tactic|
  simp (disch := omega) only [narrow_ofNat, ← @BitVec.ofNat_add 32, wide_small, toNat_small32,
    toInt_small32])

set_option hygiene false in
/-- Prove the facts of `Held` for a new state. -/
local macro "held" : tactic => `(tactic|
  (constructor
   all_goals try x_fact
   try (intro l lt
        have word := src l lt
        simp only [readMemory])))

/-- The words of the result after `i` steps. -/
private def Collected (r : Nat → Word) (v : Nat → BitVec 32) (k t i : Nat) (heap : Memory) : Prop :=
  ∀ j < 8, readLE heap (r 7 + BitVec.ofNat 64 (4 * j)) 4 = (rightPart v k t i j).setWidth 64

/-- What the function promises. -/
private def Shifted (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (v : Nat → BitVec 32)
    (k t : Nat) : State → Prop :=
  Returned saved ⟨coreAMD64UintShrBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 72#64, 72)]
    fun q heap => q 0 = r 7 ∧ Collected r v k t 8 heap

section
variable {v : Nat → BitVec 32} {t j : Nat} {u : Nat → Word} {g : Flags} {heap : Memory}
  (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
  (stack : Owned (reads p) (writes p) 16 (r 4 - 72#64, 72)) (top : Shown (reads p) 8 (r 4, 8))
  (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 72#64, 72) (r 7, 32))
  (back : Apart (r 4, 8) (r 7, 32))
  (code : Linked p CoreUintAMD64.image heap)
  (held : Held fs r m v k t i u heap)

include host link df stack top num gap back code held

set_option maxRecDepth 65536 in
omit gap in
/-- The end of a step. -/
private theorem next (few : k < 2 ^ 27) (lt : i < 8) (out : Collected r v k t (i + 1) heap)
    (more : i + 1 < 8 → ∀ u g, Held fs r m v k t (i + 1) u heap →
      Leads p lib ⟨coreAMD64UintShrBase + 158#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShrBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u3, u4, u6, u7, u8, u10, u11, kept, s14, s3, sg, changes, src⟩ := held
  have code' := code .uintShr
  x_run code' 158
  rw [gap32_next (by omega) (by omega), gap_four, step_up]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with lt | last
  · rw [ite_eq_right (by bv_omega)]
    refine more lt _ _ ?_
    constructor
    all_goals try x_fact
    rw [← gap_four, ← sub_literal _ (b := 4) rfl, BitVec.add_sub_cancel]
  · obtain rfl : i = 7 := by omega
    rw [ite_eq_left (by simp)]
    x_run code'
    x_run code'
    x_return
    exact ⟨trivial, out⟩

set_option maxRecDepth 65536 in
omit link df stack top back held in
/-- The lower half of a word. -/
private theorem low (_few : k < 2 ^ 27) (bits : t < 32) (small : j < 8)
    (held : Held fs r m v k t (j + k) u heap) (u9 : u 9 = (v (j + k)).setWidth 64)
    (dst : ∀ l < 8, l ≠ j → readLE heap (r 7 + BitVec.ofNat 64 (4 * l)) 4 =
      (rightPart v k t (j + k + 1) l).setWidth 64)
    (old : readLE heap (r 7 + BitVec.ofNat 64 (4 * j)) 4 =
      (rightPart v k t (j + k) j).setWidth 64)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → Held fs r m v k t (j + k) u heap →
      Collected r v k t (j + k + 1) heap →
      Leads p lib ⟨coreAMD64UintShrBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShrBase + 130#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u3, u4, u6, u7, u8, u10, u11, kept, s14, s3, sg, changes, src⟩ := held
  have at_ : BitVec.ofNat 64 (4 * (j + k)) - BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * j) := by
    rw [gap_ge (by omega), ← Nat.mul_sub, Nat.add_sub_cancel]
  have u2' : u 2 = r 7 + BitVec.ofNat 64 (4 * j) := by rw [u2, at_]
  have code' := code .uintShr
  clear u2
  x_run code' 138
  simp only [narrow_ofNat, toNat_small32 (show t < 2 ^ 32 by omega), Nat.mod_eq_of_lt bits]
    at code ⊢
  refine more _ _ _ ‹_› ?_ fun l lt => ?_
  · held
    · rw [at_]
    · intro l lt
      have word := src l lt
      simp only [readMemory]
  · rw [read_store_word _ _ _ (by omega) (by omega)]
    by_cases at_ : l = j
    · subst at_
      rw [ite_eq_left rfl, narrow_wide, rightPart_low]
    · rw [ite_eq_right at_, dst l lt at_]

set_option maxRecDepth 65536 in
omit link df stack top back held in
/-- A word that reaches two words of the result. -/
private theorem both (few : k < 2 ^ 27) (bits : t < 32) (small : j + k + 1 < 8)
    (held : Held fs r m v k t (j + k + 1) u heap)
    (u9 : u 9 = (v (j + k + 1)).setWidth 64) (dst : Collected r v k t (j + k + 1) heap)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → Held fs r m v k t (j + k + 1) u heap →
      Collected r v k t (j + k + 1 + 1) heap →
      Leads p lib ⟨coreAMD64UintShrBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShrBase + 115#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  have next : j + 1 + k = j + k + 1 := by omega
  have low := fun u g heap code =>
    @low p lib fs m r f k v t (j + 1) u g heap host num gap code few bits (by omega)
  rw [next] at low
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u3, u4, u6, u7, u8, u10, u11, kept, s14, s3, sg, changes, src⟩ := held
  have code' := code .uintShr
  have old := dst j (by omega)
  x_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · have zero : t = 0 := by
      have := congrArg BitVec.toNat h
      rwa [narrow_ofNat, toNat_small32 (by omega)] at this
    refine low _ _ _ ‹_› (by held) (by x_fact) (fun l lt ne => ?_) (dst _ (by omega)) more
    rw [dst l lt, rightPart_other v k t (j + k + 1) (by omega) fun _ => zero]
  · have pos : t ≠ 0 := fun eq => h (by rw [eq]; rfl)
    have at_ : BitVec.ofNat 64 (4 * (j + k + 1)) - BitVec.ofNat 64 (4 * k) - 4#64 =
        BitVec.ofNat 64 (4 * j) := by
      rw [gap_ge (by omega), show 4 * (j + k + 1) - 4 * k = 4 * j + 4 by omega, BitVec.ofNat_add,
        BitVec.add_sub_cancel]
    have u8' : u 8 = r 7 + BitVec.ofNat 64 (4 * j) := by rw [u8, at_]
    clear u8
    x_run code' 130
    simp only [narrow_ofNat, toNat_small32 (show 32 - t < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show 32 - t < 32 by omega)] at code ⊢
    refine low _ _ _ ‹_› ?_ (by x_fact) (fun l lt ne => ?_) ?_ more
    · held
      · rw [sub_literal _ (b := 4) (c := 18446744073709551612) rfl] at at_
        rw [at_]
      · intro l lt
        have word := src l lt
        simp only [readMemory]
    · rw [read_store_word _ _ _ (by omega) (by omega)]
      by_cases eq : l = j
      · subst eq
        rw [ite_eq_left rfl, narrow_wide, rightPart_high _ _ _ pos]
      · rw [ite_eq_right eq, dst l lt,
          rightPart_other v k t (j + k + 1) (by omega) fun _ => by omega]
    · rw [read_store_word _ _ _ (by omega) (by omega), ite_eq_right (by omega),
        dst (j + 1) (by omega)]

set_option maxRecDepth 65536 in
omit link df top back in
/-- One step. -/
private theorem turn (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → Held fs r m v k t i u heap →
      Collected r v k t (i + 1) heap →
      Leads p lib ⟨coreAMD64UintShrBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShrBase + 158#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  have low := fun j u g heap code => @low p lib fs m r f k v t j u g heap host num gap code few bits
  have both := fun j u g heap code =>
    @both p lib fs m r f k v t j u g heap host num gap code few bits
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u3, u4, u6, u7, u8, u10, u11, kept, s14, s3, sg, changes, src⟩ := held
  have code' := code .uintShr
  have word := src i lt
  x_run code'
  simp only [gap32_pos (show i < 2 ^ 30 by omega) (show k < 2 ^ 30 by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain ⟨d, rfl⟩ : ∃ d, i = d + k + 1 := ⟨i - k - 1, by omega⟩
    x_run code' 115
    exact both d _ _ _ ‹_› lt (by held) (by x_fact) dst more
  · x_run code'
    simp only [gap32_zero (show i < 2 ^ 30 by omega) (show k < 2 ^ 30 by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · obtain rfl := h
      x_run code' 130
      have low := low 0
      rw [Nat.zero_add] at low
      refine low _ _ _ ‹_› (by omega) (by held) (by x_fact) (fun l lt ne => ?_) (dst _ (by omega))
        more
      rw [dst l lt, rightPart_other v i t i (by omega) fun _ => by omega]
    · refine more _ _ _ ‹_› (by held) fun l lt => ?_
      rw [dst l lt, rightPart_other v k t i (by omega) fun _ => by omega]

/-- The whole loop. -/
private theorem loop (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap) :
    Leads p lib ⟨coreAMD64UintShrBase + 158#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  obtain ⟨n, count⟩ : ∃ n, i + n = 7 := ⟨7 - i, by omega⟩
  induction n generalizing i u g heap with
  | zero =>
    exact turn host stack num gap code held few bits lt dst
      fun u g heap code held out => next host link df stack top num back code held few lt out
        fun lt => by omega
  | succ n ih =>
    exact turn host stack num gap code held few bits lt dst
      fun u g heap code held out => next host link df stack top num back code held few lt out
        fun lt u g held => ih code held lt out (by omega)

end

set_option maxRecDepth 65536 in
/-- The right shift of the number at RDI by ESI bits. -/
theorem leads_uintShr (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 72#64, 72)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 72#64, 72) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32)) :
    Leads p lib ⟨coreAMD64UintShrBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintShrBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 72#64, 72)]
        fun q heap => q 0 = r 7 ∧ number heap (r 7) 32 =
          number m (r 7) 32 / 2 ^ ((r 6).setWidth 32).toNat) := by
  have loop := fun v k t i u g heap => @loop p lib fs m r f i k v t u g heap host link df stack
    top num gap back
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintShr
  x_run code' 158
  refine (loop (fun j => (readLE m (r 7 + BitVec.ofNat 64 (4 * j)) 4).setWidth 32)
    (((r 6).setWidth 32).toNat / 32) (((r 6).setWidth 32).toNat % 32) 0 _ _ _ ‹_› ?_
    (words_lt _) (Nat.mod_lt _ (by decide)) (by decide) ?_).mono fun s h =>
      { h with out := ⟨h.out.1, ?_⟩ }
  · have few := words_lt ((r 6).setWidth 32)
    held
    · rw [word_count, negated few, gap32, gap_shift (by omega)]
    · exact bits_before _
    · exact bit_count _
    · rw [word_count, negated few]
    · rw [word_count, inverted few, gap32, gap_shift (by omega), Nat.mul_succ, BitVec.ofNat_add,
        minus_four]
    · intro j lt
      clear * - lt gap num stack
      interval_cases j <;> simp only [readMemory, addLiterals, BitVec.add_assoc, BitVec.add_zero,
        Nat.reduceMul, BitVec.ushiftRight_zero, load_first_32 (k := 8) (by decide) (by decide),
        load_wide (k := 4) (n := 32) (by decide) (by decide),
        load_part_32 (k := 8) (s := 32) (by decide) (by decide) (by decide), Nat.reduceDiv]
  · intro j lt
    rw [rightPart_zero]
    clear * - lt gap num stack
    interval_cases j <;> simp only [readMemory, BitVec.add_zero, Nat.reduceMul] <;> rfl
  · have words := total_congr (k := 8) fun j lt => congrArg BitVec.toNat (h.out.2 j lt)
    rw [number_words _ _ 8, number_words _ _ 8]
    refine words.trans ?_
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    rw [rightPart_total _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    simp only [limb_low]

end BtcLean.Impl.ISA.X86.Chain
