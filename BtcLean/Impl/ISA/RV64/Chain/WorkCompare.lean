import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.RV64.Chain.UintCompare

/-!
  # The order of the candidates for the active chain in Core on RV64

  `CBlockIndexWorkComparator` orders block index entries. Core activates the
  last one. More work wins. Among entries with the same work the one with the
  smaller sequence number wins, because its block arrived first. Two entries
  that agree in both are ordered by their addresses.

  Checked claims:
  * `leads_workCompare`: the function returns whether the first entry comes
    before the second.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell a b : Word} {m : Memory} {r : Nat → Word}

/-- The sequence number of the entry at `a`. -/
def sequence (m : Memory) (a : Word) : Int := ((readLE m (a + 140#64) 4).setWidth 32).toInt

/-- The entry at `a` comes before the entry at `b`: it has less work, or the
same work and a later arrival, or the higher address if all else agrees. -/
def Before (m : Memory) (a b : Word) : Prop :=
  number m (a + 40#64) 32 < number m (b + 40#64) 32 ∨
    number m (a + 40#64) 32 = number m (b + 40#64) 32 ∧
      (sequence m b < sequence m a ∨ sequence m a = sequence m b ∧ b.toNat < a.toNat)

instance instDecidableBefore : Decidable (Before m a b) := by unfold Before; infer_instance

private theorem order_less_iff (x y : Nat) : (order x y).toInt < 0 ↔ x < y := by
  rw [order]
  split_ifs with h h' <;> simp [h]

set_option maxRecDepth 65536 in
/-- `CBlockIndexWorkComparator` returns whether the entry A1 comes before the
entry A2. -/
theorem leads_workCompare (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (uint : Linked p CoreUintRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 96#64, 96))
    (one : Shown p.readable 4 (r 11 + 40#64, 104)) (two : Shown p.readable 4 (r 12 + 40#64, 104))
    (first : Apart (r 2 - 96#64, 96) (r 11 + 40#64, 104))
    (second : Apart (r 2 - 96#64, 96) (r 12 + 40#64, 104)) :
    Leads p lib ⟨coreRV64WorkCompareBase, r, m⟩
      (Returned ⟨coreRV64WorkCompareBase, r, m⟩ [(r 2 - 96#64, 96)] fun q _ =>
        q 10 = flag (decide (Before m (r 11) (r 12)))) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have work (heap : Memory) (changes : Changes [(r 2 - 96#64, 96)] m heap) :
      number heap (r 11 + 40#64) 32 = number m (r 11 + 40#64) 32 ∧
        number heap (r 12 + 40#64) 32 = number m (r 12 + 40#64) 32 :=
    ⟨number_changes changes (by region), number_changes changes (by region)⟩
  have code' := code .workCompare
  rv_run code'
  rv_call leads_uintCompare host uint with q heap changes result
  rw [(work _ ?_).1, (work _ ?_).2] at result
  rotate_left
  · region
  · region
  have code' := code .workCompare
  rv_run code' 58 60
  simp only [← Int.lt_add_one_iff, Int.zero_add, order_le_iff]
  refine leads_branch (fun le => ?_) fun more => ?_
  · rv_run code' 58 60
    rv_call leads_uintCompare host uint with q heap changes result
    rw [(work _ ?_).1, (work _ ?_).2] at result
    rotate_left
    · region
    · region
    have code' := code .workCompare
    rv_run code' 58 60
    simp only [order_less_iff]
    refine leads_branch (fun less => ?_) fun _ => ?_
    · rv_run code' 58
      rv_run code'
      rv_return
      rw [decide_eq_true (.inl less)]
      rfl
    have same : number m (r 11 + 40#64) 32 = number m (r 12 + 40#64) 32 := by omega
    rv_run code' 58 60
    simp only [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    refine leads_branch (fun early => ?_) fun late => ?_
    · rv_run code'
      rv_run code'
      rv_return
      rw [decide_eq_false]
      · rfl
      unfold Before sequence
      omega
    rv_run code' 58 60
    simp only [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    refine leads_branch (fun later => ?_) fun _ => ?_
    · rv_run code' 58
      rv_run code'
      rv_return
      rw [decide_eq_true (.inr ⟨same, .inl later⟩)]
      rfl
    · rv_run code' 58
      rv_run code'
      rv_return
      have rule : Before m (r 11) (r 12) ↔ (r 12).toNat < (r 11).toNat := by
        unfold Before sequence
        omega
      by_cases h : (r 12).toNat < (r 11).toNat
      · rw [ite_eq_left h, decide_eq_true (rule.mpr h)]
        rfl
      · rw [ite_eq_right h, decide_eq_false (mt rule.mp h)]
        rfl
  · rv_run code'
    rv_run code'
    rv_return
    rw [decide_eq_false fun h => h.elim (fun h => by omega) fun h => by omega]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
