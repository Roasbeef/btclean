import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Shift
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The left shift of 256-bit numbers in Core on x86-64

  The function copies the number to its frame, clears the number and adds the
  two halves of every shifted word to their places.

  Checked claims:
  * `leads_uintShl`: the function multiplies the number at RDI by two to the
    power of its second argument and drops everything from 2^256 on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

/-- The whole words of the shift. -/
private theorem word_count (x : BitVec 32) :
    (x >>> 5).setWidth 64 = BitVec.ofNat 64 (x.toNat / 32) := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

private theorem mask (x : BitVec 32) : (x &&& 31#32).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

/-- The remaining bits. -/
private theorem bit_count (x : BitVec 32) :
    (x &&& 31#32).setWidth 64 = BitVec.ofNat 64 (x.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat, mask, BitVec.toNat_ofNat]
  omega

/-- The bits that move to the next word. -/
private theorem bits_after (x : BitVec 32) :
    (32#32 - (x &&& 31#32)).setWidth 64 = BitVec.ofNat 64 (32 - x.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat, BitVec.toNat_sub, mask, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The registers and the frame of the loop when it handles word `i`. -/
private structure Held (fs : Word) (r : Nat → Word) (m : Memory) (v : Nat → BitVec 32)
    (k t i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  u0 : u 0 = BitVec.ofNat 64 (k + i)
  u2 : u 2 = r 4 - 56#64 + BitVec.ofNat 64 (4 * i)
  u4 : u 4 = r 4 - 56#64
  u6 : u 6 = BitVec.ofNat 64 t
  u7 : u 7 = r 7 + BitVec.ofNat 64 (4 * (k + i))
  u9 : u 9 = r 7
  u10 : u 10 = r 4 - 24#64
  u11 : u 11 = BitVec.ofNat 64 (32 - t)
  kept : Keeps [5, 12, 13, 14, 15, 48] u r
  s3 : readLE heap (r 4 - 8#64) 8 = r 3
  sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 7, 32), (r 4 - 56#64, 56)] m heap
  src : ∀ j < 8, readLE heap (r 4 - 56#64 + BitVec.ofNat 64 (4 * j)) 4 = (v j).setWidth 64

/-- Write the 32-bit operations on small numbers as operations on the numbers. -/
local macro "small" : tactic => `(tactic|
  simp (disch := omega) only [narrow_ofNat, ← @BitVec.ofNat_add 32, wide_small, toNat_small32,
    toInt_small32])

set_option hygiene false in
/-- Prove the facts of `Held` for a new state. -/
local macro "held" : tactic => `(tactic|
  (constructor
   all_goals try x_fact
   try (intro j lt
        have word := src j lt
        simp only [readMemory])))

/-- The words of the result after `i` steps. -/
private def Collected (r : Nat → Word) (v : Nat → BitVec 32) (k t i : Nat) (heap : Memory) : Prop :=
  ∀ j < 8, readLE heap (r 7 + BitVec.ofNat 64 (4 * j)) 4 = (leftPart v k t i j).setWidth 64

/-- What the function promises. -/
private def Shifted (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (v : Nat → BitVec 32)
    (k t : Nat) : State → Prop :=
  Returned saved ⟨coreAMD64UintShlBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 56#64, 56)] fun q heap =>
    q 0 = r 7 ∧ Collected r v k t 8 heap

section
variable {v : Nat → BitVec 32} {k t i : Nat} {u : Nat → Word} {g : Flags} {heap : Memory}
  (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
  (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
  (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 56#64, 56) (r 7, 32))
  (back : Apart (r 4, 8) (r 7, 32))
  (code : Linked p CoreUintAMD64.image heap)
  (held : Held fs r m v k t i u heap)

include host link df stack top num gap back code held

set_option maxRecDepth 65536 in
omit gap in
/-- The end of a step. -/
private theorem next (few : k < 2 ^ 27) (lt : i < 8) (out : Collected r v k t (i + 1) heap)
    (more : i + 1 < 8 → ∀ u g, Held fs r m v k t (i + 1) u heap →
      Leads p lib ⟨coreAMD64UintShlBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShlBase + 122#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u4, u6, u7, u9, u10, u11, kept, s3, sg, changes, src⟩ := held
  have code' := code .uintShl
  x_run code' 138
  small
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with lt | last
  · rw [ite_eq_right (by bv_omega)]
    refine more lt _ _ ?_
    constructor
    all_goals first | rfl | (x_fact; done) | (x_fact; rfl)
  · obtain rfl : i = 7 := by omega
    rw [ite_eq_left (by simp)]
    x_run code'
    x_run code'
    x_return
    exact ⟨trivial, out⟩

set_option maxRecDepth 65536 in
omit link df stack top back in
/-- The lower half of a word. -/
private theorem low (bits : t < 32) (small : k + i < 8) (u8 : u 8 = (v i).setWidth 64)
    (dst : ∀ j < 8, j ≠ k + i + 1 → readLE heap (r 7 + BitVec.ofNat 64 (4 * j)) 4 =
      (leftPart v k t i j).setWidth 64)
    (above : k + i + 1 < 8 → readLE heap (r 7 + BitVec.ofNat 64 (4 * (k + i + 1))) 4 =
      (leftPart v k t (i + 1) (k + i + 1)).setWidth 64)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → Held fs r m v k t i u heap →
      Collected r v k t (i + 1) heap →
      Leads p lib ⟨coreAMD64UintShlBase + 122#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShlBase + 114#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u4, u6, u7, u9, u10, u11, kept, s3, sg, changes, src⟩ := held
  have code' := code .uintShl
  have old := dst (k + i) small (by omega)
  x_run code' 122
  simp only [narrow_ofNat, toNat_small32 (show t < 2 ^ 32 by omega), Nat.mod_eq_of_lt bits]
    at code ⊢
  refine more _ _ _ ‹_› ?_ fun j lt => ?_
  · held
  · by_cases at_ : j = k + i
    · subst at_
      simp only [readMemory, BitVec.ushiftRight_zero, narrow_wide]
      rw [leftPart_low, BitVec.or_comm]
    · by_cases next : j = k + i + 1
      · subst next
        simp only [readMemory, above lt]
      · simp only [readMemory, dst j lt next]
        rw [leftPart_other _ _ _ _ at_ fun eq => absurd eq next]

set_option maxRecDepth 65536 in
omit link df top back in
/-- One step. -/
private theorem turn (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → Held fs r m v k t i u heap →
      Collected r v k t (i + 1) heap →
      Leads p lib ⟨coreAMD64UintShlBase + 122#64, u, g, heap, fs⟩ (Shifted r f m fs v k t)) :
    Leads p lib ⟨coreAMD64UintShlBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
  have low := fun u g heap code held =>
    @low p lib fs m r f v k t i u g heap host num gap code held bits
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u0, u2, u4, u6, u7, u9, u10, u11, kept, s3, sg, changes, src⟩ := held
  have code' := code .uintShl
  have word := src i lt
  x_run code'
  small
  refine leads_branch (fun h => ?_) fun h => ?_
  · have few : k + i ≤ 6 := by omega
    x_run code'
    small
    refine leads_branch (fun h => ?_) fun h => ?_
    · have zero : t = 0 := by
        have := congrArg BitVec.toNat h
        rwa [toNat_small32 (by omega)] at this
      refine low _ _ _ ‹_› (by held) (by omega) (by x_fact) (fun j lt _ => dst j lt)
        (fun lt => ?_) more
      rw [dst _ lt, leftPart_other _ _ _ _ (by omega) fun _ => zero]
    · have pos : t ≠ 0 := fun eq => h (by rw [eq])
      have old := dst (k + i + 1) (by omega)
      x_run code' 114
      simp only [narrow_ofNat, toNat_small32 (show 32 - t < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show 32 - t < 32 by omega)] at code ⊢
      refine low _ _ _ ‹_› (by held) (by omega) (by x_fact) ?_ ?_ more
      · intro j lt ne
        simp only [readMemory, dst j lt]
      · intro lt
        simp only [readMemory, BitVec.ushiftRight_zero, narrow_wide]
        rw [leftPart_high _ _ _ pos]
  · x_run code'
    small
    refine leads_branch (fun h => ?_) fun h => ?_
    · have h : k + i = 7 := by
        have := congrArg BitVec.toNat h
        rw [toNat_small32 (by omega)] at this
        exact this
      x_run code' 114
      refine low _ _ _ ‹_› (by held) (by omega) (by x_fact) (fun j lt _ => dst j lt)
        (fun lt => ?_) more
      omega
    · have h : k + i ≠ 7 := fun eq => h (by rw [eq])
      refine more _ _ _ ‹_› (by held) fun j lt => ?_
      rw [dst j lt, leftPart_other _ _ _ _ (by omega) fun _ => by omega]

/-- The whole loop. -/
private theorem loop (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap) :
    Leads p lib ⟨coreAMD64UintShlBase + 138#64, u, g, heap, fs⟩ (Shifted r f m fs v k t) := by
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
/-- The left shift of the number at RDI by ESI bits. -/
theorem leads_uintShl (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 56#64, 56) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32)) :
    Leads p lib ⟨coreAMD64UintShlBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintShlBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 56#64, 56)]
        fun q heap => q 0 = r 7 ∧ number heap (r 7) 32 =
          number m (r 7) 32 * 2 ^ ((r 6).setWidth 32).toNat % 2 ^ 256) := by
  have loop := fun v k t i u g heap => @loop p lib fs m r f v k t i u g heap host link df stack
    top num gap back
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintShl
  x_run code' 138
  refine (loop (fun j => (readLE m (r 7 + BitVec.ofNat 64 (4 * j)) 4).setWidth 32)
    (((r 6).setWidth 32).toNat / 32) (((r 6).setWidth 32).toNat % 32) 0 _ _ _ ‹_› ?_
    (by omega) (Nat.mod_lt _ (by decide)) (by decide) ?_).mono fun s h =>
      { h with out := ⟨h.out.1, ?_⟩ }
  · held
    · exact word_count _
    · exact bit_count _
    · rw [word_count, shift_two, Nat.add_zero]
    · exact bits_after _
    · intro j lt
      clear * - lt gap num stack
      interval_cases j <;> simp only [readMemory, addLiterals, BitVec.add_assoc, BitVec.add_zero,
        Nat.reduceMul, BitVec.ushiftRight_zero, load_first_32 (k := 8) (by decide) (by decide),
        load_wide (k := 4) (n := 32) (by decide) (by decide),
        load_part_32 (k := 8) (s := 32) (by decide) (by decide) (by decide), Nat.reduceDiv]
  · intro j lt
    rw [leftPart_zero]
    clear * - lt gap num stack
    interval_cases j <;> simp only [readMemory, BitVec.add_zero, Nat.reduceMul] <;> rfl
  · have words := total_congr (k := 8) fun j lt => congrArg BitVec.toNat (h.out.2 j lt)
    rw [number_words _ _ 8, number_words _ _ 8]
    refine words.trans ?_
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    rw [leftPart_total _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    simp only [limb_low]

end BtcLean.Impl.ISA.X86.Chain
