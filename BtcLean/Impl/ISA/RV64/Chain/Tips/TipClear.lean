import BtcLean.Impl.ISA.RV64.Chain.EntrySet.NodesAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.TreeNext

/-!
  # The deletion of a small set of candidate tips in Core on RV64

  `erase` calls `_M_erase` when the set gets empty. The set has at most one node then.

  Checked claims:
  * `leads_tipClear`: `_M_erase` returns the block of the node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell q : Word} {t : Shape}
  {m : Memory} {r : Nat → Word}

/-- The blocks of nodes with 40 bytes. -/
def smallNodes (xs : List Word) : List (Word × Nat) := xs.map fun x => (x, 40)

/-- A tree without nodes is a leaf. -/
theorem childless (none : t.list = []) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node => simp [Shape.list] at none

set_option maxRecDepth 65536 in
/-- `_M_erase` returns the block of the node of a tree that has at most one node. -/
theorem leads_tipClear (host : Host p lib cell m) (code : ChainCode p m)
    (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208))
    (stackTaken : H.Owned m (r 2 - 4208#64) 4208) (tree : Planted m t (r 10) q)
    (small : t.list.length ≤ 1) (own : ∀ x ∈ t.list, Owned p.readable p.writable 8 (x, 40))
    (live : ∀ x ∈ t.list, H.block m x 40)
    (gap : ∀ x ∈ t.list, Apart (r 2 - 4208#64, 4208) (x, 40)) :
    Leads p lib ⟨coreRV64TipClearBase, r, m⟩ (Handed H ⟨coreRV64TipClearBase, r, m⟩
      (smallNodes t.list ++ [(r 2 - 4208#64, 4208)]) fun _ heap =>
        Since H (smallNodes t.list) [(r 2 - 4208#64, 4208)] 0 m heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipClear
  rv_run code'
  refine leads_pause (known := fun heap => Changes [(r 2 - 112#64, 112)] m heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = r 23 ∧ readLE heap (r 2 - 80#64) 8 = r 24 ∧
    readLE heap (r 2 - 88#64) 8 = r 25 ∧ readLE heap (r 2 - 104#64) 8 = readLE m cell 8 ∧
    Host p lib cell heap ∧ ChainCode p heap)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, host, code⟩ ?_
  rintro heap ⟨step, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, host, code⟩
  have frame : Part (r 2 - 112#64, 112) (r 2 - 4208#64, 4208) := by region
  have same : Frozen p m heap := changes_frozen step (by simpa using by region)
  have guardCopy : Copy m heap cell cell 8 := fixed_copy same guardFixed
  have first : Since H [] [(r 2 - 4208#64, 4208)] 0 m heap := .changes
    (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩))
    (List.forall_mem_singleton.mpr stackTaken)
  have code' := code.chain .tipClear
  by_cases none : r 10 = 0#64
  · have empty := tree.none none
    rw [ite_eq_left none]
    rv_run code' 342
    rv_run code'
    rw [empty]
    exact handed_back link rfl (by rv_fact) (by rv_keeps) first.keeps first
  obtain ⟨a, r10⟩ : ∃ a, r 10 = a := ⟨_, rfl⟩
  rw [r10] at tree none
  cases t with
  | leaf => exact absurd tree none
  | node red l y s =>
    obtain ⟨rfl, _, _, _, left, right⟩ := tree
    simp only [Shape.list, List.length_append, List.length_cons] at small
    obtain rfl := childless (List.eq_nil_of_length_eq_zero (by omega : l.list.length = 0))
    obtain rfl := childless (List.eq_nil_of_length_eq_zero (by omega : s.list.length = 0))
    replace left : readLE m (a + 16#64) 8 = 0#64 := left
    replace right : readLE m (a + 24#64) 8 = 0#64 := right
    have mine := own a (by simp [Shape.list])
    have block := live a (by simp [Shape.list])
    have away := gap a (by simp [Shape.list])
    have here : Copy m heap a a 40 := changes_copy step (by simpa using away.mono frame)
    have block : H.block heap a 40 := first.blocks a 40 (by decide) none block (by simp)
    have one : smallNodes (Shape.node red .leaf a .leaf).list = [(a, 40)] := rfl
    rw [one]
    rw [ite_eq_right (r10.symm ▸ none)]
    rv_run code' 342
    rv_run code' 342
    rv_heap (leads_delete (H := H) (n := 40) cover) with v out after others gone
    have code' := code.chain .tipClear
    have saved : Copy heap out (r 2 - 112#64) (r 2 - 112#64) 112 :=
      keeps_copy others (used_part (first.owned stackTaken) frame) (List.forall_mem_cons.mpr
        ⟨(away.mono frame).symm, List.forall_mem_singleton.mpr (by region)⟩)
    have guardCopy2 : Copy heap out cell cell 8 := fixed_copy after guardFixed
    have total : Since H [(a, 40)] [(r 2 - 4208#64, 4208)] 0 m out :=
      first.before (.release gone) (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
    rv_run code' 342
    rv_run code' 342
    rv_run code'
    exact handed_back link rfl (by rv_fact) (by rv_keeps) total.keeps total

end BtcLean.Impl.ISA.RV64.Chain
