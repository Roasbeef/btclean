import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.Symbolic.Shift

/-!
  # The left shift of 256-bit numbers in Core on RV64

  The function copies the number to its frame, clears the number and adds the
  two halves of every shifted word to their places.

  Checked claims:
  * `leads_uintShl`: the function multiplies the number at A0 by two to the
    power of its second argument and drops everything from 2^256 on.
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
  u6 : u 6 = BitVec.ofNat 64 (32 - t)
  u10 : u 10 = BitVec.ofNat 64 t
  u11 : u 11 = BitVec.ofNat 64 (k + i)
  u14 : u 14 = r 10 + BitVec.ofNat 64 (4 * (k + i))
  u15 : u 15 = r 2 - 88#64 + BitVec.ofNat 64 (4 * i)
  u16 : u 16 = 6#64
  u17 : u 17 = r 2 - 56#64
  u18 : u 18 = r 10
  u19 : u 19 = cell
  u28 : u 28 = 7#64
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
   try (intro j lt
        have word := src j lt
        simp only [readMemory])))

/-- The words of the result after `i` steps. -/
private def Collected (r : Nat → Word) (v : Nat → BitVec 32) (k t i : Nat) (heap : Memory) : Prop :=
  ∀ j < 8, readLE heap (r 10 + BitVec.ofNat 64 (4 * j)) 4 = (leftPart v k t i j).setWidth 64

/-- What the function promises. -/
private def Shifted (r : Nat → Word) (m : Memory) (v : Nat → BitVec 32) (k t : Nat) :
    State → Prop :=
  Returned ⟨coreRV64UintShlBase, r, m⟩ [(r 10, 32), (r 2 - 4192#64, 4192)] fun q heap =>
    q 10 = r 10 ∧ Collected r v k t 8 heap

section
variable {v : Nat → BitVec 32} {k t i : Nat} {u : Nat → Word} {heap : Memory}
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
      Leads p lib ⟨coreRV64UintShlBase + 138#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShlBase + 128#64, u, heap⟩ (Shifted r m v k t) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u14, u15, u16, u17, u18, u19, u28, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have code' := code .uintShl
  rv_run code' 138
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with lt | last
  · rw [ite_eq_right (by bv_omega)]
    refine more lt _ ?_
    constructor
    all_goals try rv_fact
    · exact count_up (by omega)
    · rw [← Nat.add_assoc]
  · obtain rfl : i = 7 := by omega
    rw [ite_eq_left (by simp)]
    rv_run code'
    rv_run code'
    rv_return
    exact ⟨trivial, out⟩

omit link stack in
set_option maxRecDepth 65536 in
/-- The lower half of a word. -/
private theorem low (bits : t < 32) (small : k + i < 8) (u13 : u 13 = (v i).signExtend 64)
    (dst : ∀ j < 8, j ≠ k + i + 1 → readLE heap (r 10 + BitVec.ofNat 64 (4 * j)) 4 =
      (leftPart v k t i j).setWidth 64)
    (top : k + i + 1 < 8 → readLE heap (r 10 + BitVec.ofNat 64 (4 * (k + i + 1))) 4 =
      (leftPart v k t (i + 1) (k + i + 1)).setWidth 64)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Held cell r m v k t i u heap →
      Collected r v k t (i + 1) heap →
      Leads p lib ⟨coreRV64UintShlBase + 128#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShlBase + 118#64, u, heap⟩ (Shifted r m v k t) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u14, u15, u16, u17, u18, u19, u28, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have code' := code .uintShl
  have old := dst (k + i) small (by omega)
  rv_run code' 128
  rw [shift_amount bits] at code ⊢
  refine more _ _ ‹_› ?_ fun j lt => ?_
  · held
  · by_cases at_ : j = k + i
    · subst at_
      simp only [readMemory, BitVec.ushiftRight_zero, BitVec.setWidth_or, narrow_signed]
      rw [leftPart_low, BitVec.setWidth_or]
    · by_cases above : j = k + i + 1
      · subst above
        simp only [readMemory, top lt]
      · simp only [readMemory, dst j lt above]
        rw [leftPart_other _ _ _ _ at_ fun eq => absurd eq above]

omit link in
set_option maxRecDepth 65536 in
/-- One step. -/
private theorem turn (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Held cell r m v k t i u heap →
      Collected r v k t (i + 1) heap →
      Leads p lib ⟨coreRV64UintShlBase + 128#64, u, heap⟩ (Shifted r m v k t)) :
    Leads p lib ⟨coreRV64UintShlBase + 138#64, u, heap⟩ (Shifted r m v k t) := by
  have low := fun u heap code held => @low p lib cell m r v k t i u heap host num gap code held bits
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u6, u10, u11, u14, u15, u16, u17, u18, u19, u28, kept, s1, s8, s9, s18, s19, sg,
    changes, src⟩ := held
  have code' := code .uintShl
  have word := src i lt
  rv_run code'
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have small : k + i ≤ 6 := by
      have : (6#64).toInt = 6 := rfl
      omega
    rv_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · have zero : t = 0 := by
        have := congrArg BitVec.toNat h
        rwa [toNat_small (by omega)] at this
      refine low _ _ ‹_› (by held) (by omega) (by rv_fact) (fun j lt _ => dst j lt)
        (fun lt => ?_) more
      rw [dst _ lt, leftPart_other _ _ _ _ (by omega) fun _ => zero]
    · have pos : t ≠ 0 := fun eq => h (by rw [eq])
      have old := dst (k + i + 1) (by omega)
      rv_run code' 118
      rw [shift_amount (by omega)] at code ⊢
      refine low _ _ ‹_› (by held) (by omega) (by rv_fact) ?_ ?_ more
      · intro j lt ne
        simp only [readMemory, dst j lt]
      · intro lt
        simp only [readMemory, BitVec.ushiftRight_zero, BitVec.setWidth_or, narrow_signed]
        rw [leftPart_high _ _ _ pos, BitVec.setWidth_or]
  · rv_run code'
    rw [narrow_ofNat, signed_small (by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · have h : k + i = 7 := by
        have := congrArg BitVec.toNat h
        rw [toNat_small (by omega)] at this
        exact this
      rv_run code' 118
      refine low _ _ ‹_› (by held) (by omega) (by rv_fact) (fun j lt _ => dst j lt)
        (fun lt => ?_) more
      omega
    · have h : k + i ≠ 7 := fun eq => h (by rw [eq])
      have small : 6 < k + i := by
        have : (6#64).toInt = 6 := rfl
        omega
      refine more _ _ ‹_› (by held) fun j lt => ?_
      rw [dst j lt, leftPart_other _ _ _ _ (by omega) fun _ => by omega]

/-- The whole loop. -/
private theorem loop (few : k < 2 ^ 27) (bits : t < 32) (lt : i < 8)
    (dst : Collected r v k t i heap) :
    Leads p lib ⟨coreRV64UintShlBase + 138#64, u, heap⟩ (Shifted r m v k t) := by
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
/-- The left shift of the number at A0 by A1 bits. -/
theorem leads_uintShl (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (num : Owned p.readable p.writable 4 (r 10, 32))
    (gap : Apart (r 2 - 4192#64, 4192) (r 10, 32)) :
    Leads p lib ⟨coreRV64UintShlBase, r, m⟩
      (Returned ⟨coreRV64UintShlBase, r, m⟩ [(r 10, 32), (r 2 - 4192#64, 4192)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 =
          number m (r 10) 32 * 2 ^ ((r 11).setWidth 32).toNat % 2 ^ 256) := by
  have loop := fun v k t i u heap => @loop p lib cell m r v k t i u heap host link stack num gap
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .uintShl
  rv_run code'
  rv_call leads_copy (n := 32) (al := 4) (be := 4) cover with q heap changes ⟨result, copy⟩
  have code' := code .uintShl
  rv_run code'
  rv_call leads_clear (n := 32) (be := 4) cover with q' heap' changes' ⟨result', zeros⟩
  have code' := code .uintShl
  rv_run code' 138
  refine (loop (fun j => (readLE m (r 10 + BitVec.ofNat 64 (4 * j)) 4).setWidth 32)
    (((r 11).setWidth 32).toNat / 32) (((r 11).setWidth 32).toNat % 32) 0 _ _ code ?_
    (by omega) (Nat.mod_lt _ (by decide)) (by decide) ?_).mono fun s h =>
      ⟨h.toBack, h.changes, h.out.1, ?_⟩
  · held
    · rw [bit_index, bits_left (by omega) (by decide)]
    · rw [bit_index]
    · rw [word_index, Nat.add_zero]
    · rw [word_index, shift_two, Nat.add_zero, BitVec.add_comm]
    · intro j lt
      simp only [readMemory]
      rw [clip_four, BitVec.add_comm 18446744073709551528#64, BitVec.add_sub_cancel]
  · intro j lt
    rw [leftPart_zero]
    simp only [readMemory]
    rfl
  · have words := total_congr (k := 8) fun j lt => congrArg BitVec.toNat (h.out.2 j lt)
    rw [number_words _ _ 8, number_words _ _ 8]
    refine words.trans ?_
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    rw [leftPart_total _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    simp only [limb_low]

end BtcLean.Impl.ISA.RV64.Chain
