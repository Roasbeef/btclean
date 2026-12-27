import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.Symbolic.Limbs
import BtcLean.Impl.ISA.Symbolic.Shift

/-!
  # The right shift of 256-bit numbers in Core on RV64

  The function copies the number to the stack and clears it. For each word of
  the copy it adds the two halves to the words where they belong.

  Checked claims:
  * `leads_uintShr`: the function writes the quotient of the number by a power
    of two.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

/-- The registers and the frame of the loop when it handles word `i`. -/
private structure Held (cell : Word) (r : Nat → Word) (m : Memory) (v : Nat → BitVec 32)
    (k t i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 96#64
  u6 : u 6 = r 2 - 56#64
  u10 : u 10 = BitVec.ofNat 64 (32 - t)
  u11 : u 11 = BitVec.ofNat 64 t
  u12 : u 12 = r 10 + (BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * k) - 4#64)
  u13 : u 13 = r 10 + (BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * k))
  u14 : u 14 = r 2 - 88#64 + BitVec.ofNat 64 (4 * i)
  u15 : u 15 = BitVec.ofNat 64 i - BitVec.ofNat 64 k
  u18 : u 18 = r 10
  u19 : u 19 = cell
  kept : Keeps [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  sg : readLE heap (r 2 - 56#64) 8 = readLE m cell 8
  changes : Changes [(r 10, 32), (r 2 - 4192#64, 4192)] m heap
  src : ∀ j < 8, readLE heap (r 2 - 88#64 + BitVec.ofNat 64 (4 * j)) 4 = (v j).setWidth 64

set_option hygiene false in
/-- Prove the facts of `Held` for a new state. -/
local macro "held" : tactic => `(tactic|
  (constructor
   all_goals try rv_fact
   try (intro l lt
        have word := src l lt
        simp only [readMemory])))

/-- The words of the result after `i` steps. -/
private def Collected (r : Nat → Word) (v : Nat → BitVec 32) (k t i : Nat) (heap : Memory) : Prop :=
  ∀ j < 8, readLE heap (r 10 + BitVec.ofNat 64 (4 * j)) 4 = (rightPart v k t i j).setWidth 64

/-- What the function promises. -/
private def Shifted (r : Nat → Word) (m : Memory) (v : Nat → BitVec 32) (k t : Nat) :
    State → Prop :=
  Returned ⟨coreRV64UintShrBase, r, m⟩ [(r 10, 32), (r 2 - 4192#64, 4192)] fun q heap =>
    q 10 = r 10 ∧ Collected r v k t 8 heap

section
variable {v : Nat → BitVec 32} {k t i j : Nat} {u : Nat → Word} {heap : Memory}
  (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
  (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
  (num : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4192#64, 4192) (r 10, 32))
  (code : Linked p CoreUintRV64.image heap)
  (held : Held cell r m v k t i u heap)

include host link stack num gap code held

omit gap in
set_option maxRecDepth 65536 in
/-- The end of a step. -/
private theorem next (few : k < 2 ^ 27) (lt : i < 8) (out : Collected r v k t (i + 1) heap)
    (more : i + 1 < 8 → ∀ u, Held cell r m v k t (i + 1) u heap →
      Leads p lib ⟨coreRV64UintShrBase + 158#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShrBase + 146#64, u, heap⟩ (Shifted r m v k t) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u12, u13, u14, u15, u18, u19, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have code' := code .uintShr
  rv_run code' 158
  rw [gap_next (by omega) (by omega), gap_four, step_up]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with lt | last
  · rw [ite_eq_right (by bv_omega)]
    refine more lt _ ?_
    constructor
    all_goals try rv_fact
    rw [← gap_four, ← sub_literal _ (b := 4) rfl, BitVec.add_sub_cancel]
  · obtain rfl : i = 7 := by omega
    rw [ite_eq_left (by simp)]
    rv_run code'
    rv_run code'
    rv_return
    exact ⟨trivial, out⟩

omit link stack held in
set_option maxRecDepth 65536 in
/-- The lower half of a word. -/
private theorem low (_few : k < 2 ^ 27) (bits : t < 32) (small : j < 8)
    (held : Held cell r m v k t (j + k) u heap) (u16 : u 16 = (v (j + k)).signExtend 64)
    (dst : ∀ l < 8, l ≠ j → readLE heap (r 10 + BitVec.ofNat 64 (4 * l)) 4 =
      (rightPart v k t (j + k + 1) l).setWidth 64)
    (old : readLE heap (r 10 + BitVec.ofNat 64 (4 * j)) 4 =
      (rightPart v k t (j + k) j).setWidth 64)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Held cell r m v k t (j + k) u heap →
      Collected r v k t (j + k + 1) heap →
      Leads p lib ⟨coreRV64UintShrBase + 146#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShrBase + 130#64, u, heap⟩ (Shifted r m v k t) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u12, u13, u14, u15, u18, u19, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have at_ : BitVec.ofNat 64 (4 * (j + k)) - BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * j) := by
    rw [gap_ge (by omega), ← Nat.mul_sub, Nat.add_sub_cancel]
  have u13' : u 13 = r 10 + BitVec.ofNat 64 (4 * j) := by rw [u13, at_]
  have code' := code .uintShr
  clear u13
  rv_run code' 146
  rw [shift_amount bits] at code ⊢
  refine more _ _ ‹_› ?_ fun l lt => ?_
  · held
    · rw [at_]
    · intro l lt
      have word := src l lt
      simp only [readMemory]
  · rw [read_store_word _ _ _ (by omega) (by omega)]
    by_cases at_ : l = j
    · subst at_
      rw [ite_eq_left rfl, BitVec.setWidth_or, narrow_signed, narrow_signed, rightPart_low]
    · rw [ite_eq_right at_, dst l lt at_]

omit link stack held in
set_option maxRecDepth 65536 in
/-- A word that reaches two words of the result. -/
private theorem both (few : k < 2 ^ 27) (bits : t < 32) (small : j + k + 1 < 8)
    (held : Held cell r m v k t (j + k + 1) u heap)
    (u16 : u 16 = (v (j + k + 1)).signExtend 64) (dst : Collected r v k t (j + k + 1) heap)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Held cell r m v k t (j + k + 1) u heap →
      Collected r v k t (j + k + 1 + 1) heap →
      Leads p lib ⟨coreRV64UintShrBase + 146#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShrBase + 112#64, u, heap⟩ (Shifted r m v k t) := by
  have next : j + 1 + k = j + k + 1 := by omega
  have low := fun u heap code => @low p lib cell m r v k t (j + 1) u heap host num gap code few bits
    (by omega)
  rw [next] at low
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u12, u13, u14, u15, u18, u19, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have code' := code .uintShr
  have old := dst j (by omega)
  rv_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · have zero : t = 0 := by
      have := congrArg BitVec.toNat h
      rwa [toNat_small (by omega)] at this
    refine low _ _ ‹_› (by held) (by rv_fact) (fun l lt ne => ?_) (dst _ (by omega)) more
    rw [dst l lt, rightPart_other v k t (j + k + 1) (by omega) fun _ => zero]
  · have pos : t ≠ 0 := fun eq => h (by rw [eq])
    have at_ : BitVec.ofNat 64 (4 * (j + k + 1)) - BitVec.ofNat 64 (4 * k) - 4#64 =
        BitVec.ofNat 64 (4 * j) := by
      rw [gap_ge (by omega), show 4 * (j + k + 1) - 4 * k = 4 * j + 4 by omega, BitVec.ofNat_add,
        BitVec.add_sub_cancel]
    have u12' : u 12 = r 10 + BitVec.ofNat 64 (4 * j) := by rw [u12, at_]
    clear u12
    rv_run code' 130
    rw [shift_amount (by omega)] at code ⊢
    refine low _ _ ‹_› ?_ (by rv_fact) (fun l lt ne => ?_) ?_ more
    · held
      · rw [sub_literal _ (b := 4) (c := 18446744073709551612) rfl] at at_
        rw [at_]
      · intro l lt
        have word := src l lt
        simp only [readMemory]
    · rw [read_store_word _ _ _ (by omega) (by omega)]
      by_cases eq : l = j
      · subst eq
        rw [ite_eq_left rfl, BitVec.setWidth_or, narrow_signed, narrow_signed,
          rightPart_high _ _ _ pos]
      · rw [ite_eq_right eq, dst l lt,
          rightPart_other v k t (j + k + 1) (by omega) fun _ => by omega]
    · rw [read_store_word _ _ _ (by omega) (by omega), ite_eq_right (by omega),
        dst (j + 1) (by omega)]

omit link in
set_option maxRecDepth 65536 in
/-- One step. -/
private theorem turn (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Held cell r m v k t i u heap →
      Collected r v k t (i + 1) heap →
      Leads p lib ⟨coreRV64UintShrBase + 146#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShrBase + 158#64, u, heap⟩ (Shifted r m v k t) := by
  have low := fun j u heap code => @low p lib cell m r v k t j u heap host num gap code few bits
  have both := fun j u heap code => @both p lib cell m r v k t j u heap host num gap code few bits
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u12, u13, u14, u15, u18, u19, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have code' := code .uintShr
  have word := src i lt
  rv_run code'
  rw [gap_wide (by omega) (by omega)]
  simp only [gap_pos (show i < 2 ^ 30 by omega) (show k < 2 ^ 30 by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain ⟨d, rfl⟩ : ∃ d, i = d + k + 1 := ⟨i - k - 1, by omega⟩
    rv_run code' 112
    exact both d _ _ ‹_› lt (by held) (by rv_fact) dst more
  · rv_run code'
    simp only [gap_zero (show i < 2 ^ 30 by omega) (show k < 2 ^ 30 by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · obtain rfl := h
      rv_run code' 130
      have low := low 0
      rw [Nat.zero_add] at low
      refine low _ _ ‹_› (by omega) (by held) (by rv_fact) (fun l lt ne => ?_) (dst _ (by omega))
        more
      rw [dst l lt, rightPart_other v i t i (by omega) fun _ => by omega]
    · refine more _ _ ‹_› (by held) fun l lt => ?_
      rw [dst l lt, rightPart_other v k t i (by omega) fun _ => by omega]

/-- The whole loop. -/
private theorem loop (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap) :
    Leads p lib ⟨coreRV64UintShrBase + 158#64, u, heap⟩ (Shifted r m v k t) := by
  obtain ⟨n, count⟩ : ∃ n, i + n = 7 := ⟨7 - i, by omega⟩
  induction n generalizing i u heap with
  | zero =>
    exact turn host stack num gap code held few bits lt dst fun u heap code held out =>
      next host link stack num code held few lt out fun lt => by omega
  | succ n ih =>
    exact turn host stack num gap code held few bits lt dst fun u heap code held out =>
      next host link stack num code held few lt out fun lt u held =>
        ih code held lt out (by omega)

end

set_option maxRecDepth 65536 in
/-- The right shift of the number at A0 by A1 bits. -/
theorem leads_uintShr (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (num : Owned p.readable p.writable 4 (r 10, 32))
    (gap : Apart (r 2 - 4192#64, 4192) (r 10, 32)) :
    Leads p lib ⟨coreRV64UintShrBase, r, m⟩
      (Returned ⟨coreRV64UintShrBase, r, m⟩ [(r 10, 32), (r 2 - 4192#64, 4192)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 =
          number m (r 10) 32 / 2 ^ ((r 11).setWidth 32).toNat) := by
  have loop := fun v k t i u heap => @loop p lib cell m r v k t i u heap host link stack num gap
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .uintShr
  rv_run code'
  rv_call leads_copy (n := 32) (al := 4) (be := 4) cover with q heap changes ⟨result, copy⟩
  have code' := code .uintShr
  rv_run code'
  rv_call leads_clear (n := 32) (be := 4) cover with q' heap' changes' ⟨result', zeros⟩
  have code' := code .uintShr
  rv_run code' 158
  refine (loop (fun j => (readLE m (r 10 + BitVec.ofNat 64 (4 * j)) 4).setWidth 32)
    (((r 11).setWidth 32).toNat / 32) (((r 11).setWidth 32).toNat % 32) 0 _ _ code ?_
    (by omega) (Nat.mod_lt _ (by decide)) (by decide) ?_).mono fun s h =>
      ⟨h.toBack, h.changes, h.out.1, ?_⟩
  · held
    · rw [bit_index]
      exact bits_left (by omega) (by decide)
    · rw [bit_index]
    · rw [word_index, gap_shift_not (by omega), BitVec.add_comm]
    · rw [word_index, gap_shift (by omega), BitVec.add_comm]
    · rw [word_index]
      exact gap_wide (by decide) (by omega)
    · intro j lt
      simp only [readMemory]
      rw [clip_four, BitVec.add_comm 18446744073709551528#64, BitVec.add_sub_cancel]
  · intro j lt
    rw [rightPart_zero]
    simp only [readMemory]
    rfl
  · have words := total_congr (k := 8) fun j lt => congrArg BitVec.toNat (h.out.2 j lt)
    rw [number_words _ _ 8, number_words _ _ 8]
    refine words.trans ?_
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    rw [rightPart_total _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    simp only [limb_low]

end BtcLean.Impl.ISA.RV64.Chain
