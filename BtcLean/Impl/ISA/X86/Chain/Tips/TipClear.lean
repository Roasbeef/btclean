import BtcLean.Impl.ISA.RV64.Chain.Tips.TipClear
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode

/-!
  # The deletion of a small set of candidate tips in Core on x86-64

  `erase` calls `_M_erase` when the set gets empty. The set has at most one node then.

  Checked claims:
  * `leads_tipClear`: `_M_erase` returns the block of the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Planted Shape Since changes_copy changes_frozen childless
  fixed_copy keeps_copy smallNodes used_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs q : Word} {t : Shape}
  {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- `_M_erase` returns the block of the node of a tree that has at most one node. -/
theorem leads_tipClear (host : Host p lib fs) (code : ChainCode p m)
    (cover : lib.Covers (heapLibrary (native H))) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4216#64, 4216))
    (top : Shown (reads p) 8 (r 4, 8)) (stackTaken : H.Owned m (r 4 - 4216#64) 4224)
    (tree : Planted m t (r 7) q) (small : t.list.length ≤ 1)
    (own : ∀ x ∈ t.list, Owned (reads p) (writes p) 8 (x, 40)) (live : ∀ x ∈ t.list, H.block m x 40)
    (gap : ∀ x ∈ t.list, Apart (r 4 - 4216#64, 4224) (x, 40)) :
    Leads p lib ⟨coreAMD64TipClearBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64TipClearBase, r, f, m, fs⟩
        (smallNodes t.list ++ [(r 4 - 4216#64, 4216)]) fun _ heap =>
          Since H (smallNodes t.list) [(r 4 - 4216#64, 4216)] 0 m heap) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have wide : Part (r 4 - 4216#64, 4216) (r 4 - 4216#64, 4224) := .head (by decide)
  have code' := code.chain .tipClear
  x_run code' 44 458
  refine leads_pause (known := fun heap => Changes [(r 4 - 104#64, 104)] m heap ∧
    readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8 ∧
    readLE heap (r 4 - 88#64) 8 = r 7 ∧ ChainCode p heap)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, code⟩ ?_
  clear code code'
  rintro heap ⟨step, back, s15, s14, s13, s12, s5, s3, sg, root, code⟩
  have frame : Part (r 4 - 104#64, 104) (r 4 - 4216#64, 4216) := by region
  have same : Frozen (user p) m heap := changes_frozen (p := user p) step (by simpa using by region)
  have fixed := fixed_copy (p := user p) same guardFixed
  have first : Since H [] [(r 4 - 4216#64, 4216)] 0 m heap := .changes
    (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩))
    (List.forall_mem_singleton.mpr (used_part stackTaken wide))
  have code' := code.chain .tipClear
  refine leads_branch (fun none => ?_) fun real => ?_
  · x_run code'
    x_run code'
    rw [tree.none none]
    exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) first.keeps first
  obtain ⟨a, r7⟩ : ∃ a, r 7 = a := ⟨_, rfl⟩
  rw [r7] at tree real root
  cases t with
  | leaf => exact absurd tree real
  | node red l y s =>
    obtain ⟨rfl, _, _, _, left, right⟩ := tree
    simp only [Shape.list, List.length_append, List.length_cons] at small
    obtain rfl := childless (List.eq_nil_of_length_eq_zero (by omega : l.list.length = 0))
    obtain rfl := childless (List.eq_nil_of_length_eq_zero (by omega : s.list.length = 0))
    replace left : readLE m (a + 16#64) 8 = 0#64 := left
    replace right : readLE m (a + 24#64) 8 = 0#64 := right
    have mine : Owned (reads p) (writes p) 8 (a, 40) := own a (by simp [Shape.list])
    have block := live a (by simp [Shape.list])
    have away := gap a (by simp [Shape.list])
    have here : Copy m heap a a 40 := changes_copy step (by simpa using away.mono (by region))
    replace block : H.block heap a 40 := first.blocks a 40 (by decide) real block (by simp)
    have one : smallNodes (Shape.node red .leaf a .leaf).list = [(a, 40)] := rfl
    rw [one]
    x_run code' 424
    x_run code' 424
    refine leads_pause (known := fun e => Changes [(r 4 - 112#64, 24)] heap e ∧
      readLE e (r 4 - 112#64) 8 = 4119643#64 ∧ ChainCode p e) ⟨by region, by x_fact, code⟩ ?_
    clear code code'
    rintro e ⟨push, ret, code⟩
    have pushed : Changes [(r 4 - 4216#64, 4216)] heap e :=
      push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
    have same1 : Frozen (user p) heap e :=
      changes_frozen (p := user p) push (by simpa using by region)
    have second : Since H [] [(r 4 - 4216#64, 4216)] 0 heap e := .changes pushed
      (List.forall_mem_singleton.mpr (used_part (first.owned stackTaken) wide))
    replace first := first.trans second (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
    replace block : H.block e a 40 := second.blocks a 40 (by decide) real block (by simp)
    x_heap (leads_delete (H := H) (n := 40) cover) with v out same2 others gone
    have code' := code.chain .tipClear
    have area : Part (r 4 - 64#64, 72) (r 4 - 4216#64, 4224) := by region
    have saved : Copy e out (r 4 - 64#64) (r 4 - 64#64) 72 :=
      keeps_copy others (used_part (first.owned stackTaken) area) (List.forall_mem_cons.mpr
        ⟨(away.mono area).symm, List.forall_mem_singleton.mpr (by region)⟩)
    have before : Copy heap e (r 4 - 64#64) (r 4 - 64#64) 72 :=
      changes_copy push (by simpa using by region)
    have fixed1 := fixed_copy (p := user p) same1 guardFixed
    have fixed2 := fixed_copy (p := user p) same2 guardFixed
    have total : Since H [(a, 40)] [(r 4 - 4216#64, 4216)] 0 m out :=
      first.before (.release gone) (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
    x_run code' 458
    x_run code' 458
    x_run code'
    exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) total.keeps total

end BtcLean.Impl.ISA.X86.Chain
