import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.Before
import BtcLean.Impl.ISA.X86.Chain.Numbers
import BtcLean.Impl.ISA.X86.Chain.UintCompare

/-!
  # The order of the candidates for the active chain in Core on x86-64

  `CBlockIndexWorkComparator` orders block index entries. Core activates the
  last one. More work wins. Among entries with the same work the one with the
  smaller sequence number wins, because its block arrived first. Two entries
  that agree in both are ordered by their addresses.

  Checked claims:
  * `leads_workCompare`: the function returns whether the first entry comes
    before the second.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Before sequence flag)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- `CBlockIndexWorkComparator` returns whether the entry RSI comes before the
entry RDX. -/
theorem leads_workCompare (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (uint : Linked p CoreUintAMD64.image m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 88#64, 88)) (top : Shown (reads p) 8 (r 4, 8))
    (one : Shown (reads p) 4 (r 6 + 40#64, 104)) (two : Shown (reads p) 4 (r 2 + 40#64, 104))
    (first : Apart (r 4 - 88#64, 88) (r 6 + 40#64, 104))
    (second : Apart (r 4 - 88#64, 88) (r 2 + 40#64, 104)) :
    Leads p lib ⟨coreAMD64WorkCompareBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64WorkCompareBase, r, f, m, fs⟩ [(r 4 - 88#64, 88)] fun q _ =>
        (q 0).setWidth 8 = (flag (decide (Before m (r 6) (r 2)))).setWidth 8) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have work (heap : Memory) (changes : Changes [(r 4 - 88#64, 88)] m heap) :
      number heap (r 6 + 40#64) 32 = number m (r 6 + 40#64) 32 ∧
        number heap (r 2 + 40#64) 32 = number m (r 2 + 40#64) 32 :=
    ⟨number_changes changes (by region), number_changes changes (by region)⟩
  have code' := code .workCompare
  x_run code'
  x_call leads_uintCompare host uint with q heap changes result
  rw [(work _ ?_).1, (work _ ?_).2] at result
  rotate_left
  · region
  · region
  have code' := code .workCompare
  x_run code' 61 96
  rw [result]
  simp only [sign_le_iff]
  refine leads_branch (fun le => ?_) fun more => ?_
  · x_run code' 61 96
    x_call leads_uintCompare host uint with q heap changes result
    rw [(work _ ?_).1, (work _ ?_).2] at result
    rotate_left
    · region
    · region
    have code' := code .workCompare
    x_run code' 61
    rw [result]
    simp only [sign_less_iff]
    refine leads_branch (fun less => ?_) fun _ => ?_
    · x_run code'
      x_run code'
      x_return
      rw [decide_eq_true (.inl less)]
      rfl
    have same : number m (r 6 + 40#64) 32 = number m (r 2 + 40#64) 32 := by omega
    x_run code' 59 61
    refine leads_branch (fun early => ?_) fun late => ?_
    · x_run code'
      x_run code'
      x_return
      rw [decide_eq_false]
      · rfl
      unfold Before sequence
      omega
    x_run code' 61
    refine leads_branch (fun later => ?_) fun _ => ?_
    · x_run code'
      x_run code'
      x_return
      rw [decide_eq_true (.inr ⟨same, .inl (by unfold sequence; omega)⟩)]
      rfl
    · x_run code'
      x_run code'
      x_return
      have rule : Before m (r 6) (r 2) ↔ (r 2).toNat < (r 6).toNat := by
        unfold Before sequence
        omega
      rw [blend_read_8]
      by_cases h : (r 2).toNat < (r 6).toNat
      · rw [ite_eq_left h, decide_eq_true (rule.mpr h)]
        rfl
      · rw [ite_eq_right h, decide_eq_false (mt rule.mp h)]
        rfl
  · x_run code'
    x_run code'
    x_return
    rw [decide_eq_false fun h => h.elim (fun h => by omega) fun h => by omega]
    rfl

end BtcLean.Impl.ISA.X86.Chain
