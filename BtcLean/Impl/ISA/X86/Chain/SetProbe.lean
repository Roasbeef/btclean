import BtcLean.Impl.ISA.RV64.Chain.SetProbe
import BtcLean.Impl.ISA.X86.Chain.SetDescend

/-!
  # The two comparisons after the walk in Core on x86-64

  The walk has found the place of the outpoint. The function compares it once more
  with the node before this place. If that node is not smaller, then it holds the same
  outpoint. The second comparison chooses the side of the new node.

  Checked claims:
  * `leads_probe`: the function goes on exactly if the node is smaller.
  * `leads_side`: the register R12 tells whether the outpoint is smaller than that of
    the parent.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetAt Since Holds Planted Split keyOf keyOf_less Order
  order_less less_iff)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {fs h x : Word} {t : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {g : Flags} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The comparison with the node before the place. -/
theorem leads_probe (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m) (walk : Walking p H fs h t key k r m1 m u heap)
    (mem : x ∈ t.list) (u3 : u 3 = x) (u12 : u 12 = x + 32#64)
    (new : ∀ w g fin, Walking p H fs h t key k r m1 m w fin → w 15 = u 15 →
      (∀ y ∈ t.list, Copy heap fin y y 72) → keyOf (key x) < keyOf k →
      Leads p lib ⟨coreAMD64SetInsertBase + 264#64, w, g, fin, fs⟩ post)
    (old : ∀ w g fin, Walking p H fs h t key k r m1 m w fin → (w 0).setWidth 8 = 0#8 →
      ¬keyOf (key x) < keyOf k →
      Leads p lib ⟨coreAMD64SetInsertBase + 216#64, w, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetInsertBase + 157#64, u, g, heap, fs⟩ post := by
  have walk' := walk
  obtain ⟨saved, ⟨u4, u5, u13, u14, df⟩, step, later, set, holds⟩ := walk'
  have code' := saved.code .setInsert
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have stackTaken := site.stackTaken
  have given := site.given
  have own : Owned (reads p) (writes p) 8 (x, 72) := set.own x mem
  have gap := set.gap stackTaken mem
  have hash := set.holds x mem
  have shown : Shown (reads p) 4 (r 6, 36) := given.shown
  have fixed : Fixed (writes p) (r 6, 36) := given.fixed
  x_run code'
  x_call (leads_order (n := 32) (al := 8) (be := 4) cover.orders) with q out changes order
  have changes : Changes [(r 4 - 4184#64, 4112)] heap out := by region
  have order := order_pushed order (by region) (by region)
  have copies := walk.copies site changes
  have first := walk.call host site (w := q) (by constructor <;> x_fact) changes
  have code' := first.saved.code .setInsert
  x_run code' 216 264
  refine leads_branch (fun less => ?_) fun noLess => ?_
  · have key := order_less order hash.txid holds.txid (key x).txid.length_val k.txid.length_val
    rw [← signed_toInt] at less
    exact new q _ out first (by x_fact) copies (keyOf_less.mpr (.inl (key.mp less)))
  have mine := holds.vout
  have other : readLE heap (x + 64#64) 4 = (key x).vout.toBitVec.setWidth 64 := by
    have := hash.vout
    rwa [BitVec.add_assoc] at this
  x_run code' 216 264
  x_call (leads_order (n := 32) (al := 4) (be := 8) cover.orders) with q' fin changes back
  have changes : Changes [(r 4 - 4184#64, 4112)] out fin := by region
  have back := order_pushed back (by region) (by region)
  have copies' := first.copies site changes
  have second := first.call host site (w := q') (by constructor <;> x_fact) changes
  have both (y : Word) (mem : y ∈ t.list) : Copy heap fin y y 72 := fun i lt =>
    (copies' y mem i lt).trans (copies y mem i lt)
  obtain ⟨_, more, equal⟩ := less_iff hash holds (first.set.holds x mem) first.holds order back
  have code' := second.saved.code .setInsert
  x_run code' 216 264
  refine leads_branch (fun yes => ?_) fun noMore => ?_
  · rw [← signed_toInt] at yes
    exact old _ _ fin { second with regs := (second.regs.other (by decide)).other (by decide) }
      (by x_fact; rfl) (more yes)
  rw [← signed_toInt] at noLess noMore
  have equal := equal noLess noMore
  x_run code' 216 264
  have regs (v : Word) := ((second.regs.other (j := 2) (v := (q' 0).setWidth 32 |>.setWidth 64)
    (by decide)).other (j := 1) (v := v) (by decide)).other (j := 0) (v := 0#64) (by decide)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine old _ _ fin { second with regs := regs _ } (by x_fact; rfl) fun less => ?_
    exact absurd (congrArg BitVec.toNat yes) (equal.mp less).ne
  x_run code' 216 264
  refine leads_branch (fun less => ?_) fun le => ?_
  · exact new _ _ fin { second with regs := regs _ } (by x_fact) both (equal.mpr less)
  x_run code' 216 264
  exact old _ _ fin { second with regs := regs _ } (by x_fact; rfl) fun less => le (equal.mp less)

set_option maxRecDepth 65536 in
/-- The comparison with the parent `x` of the new node. -/
theorem leads_side (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m) (walk : Walking p H fs h t key k r m1 m u heap)
    (mem : x ∈ t.list) (u15 : u 15 = x)
    (next : ∀ w g fin, Walking p H fs h t key k r m1 m w fin → w 15 = x →
      (∀ y ∈ t.list, Copy heap fin y y 72) →
      (w 12 = 1#64 ∧ keyOf k < keyOf (key x) ∨ w 12 = 0#64 ∧ ¬keyOf k < keyOf (key x)) →
      Leads p lib ⟨coreAMD64SetInsertBase + 275#64, w, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetInsertBase + 264#64, u, g, heap, fs⟩ post := by
  have walk' := walk
  obtain ⟨saved, ⟨u4, u5, u13, u14, df⟩, step, later, set, holds⟩ := walk'
  have code' := saved.code .setInsert
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have stackTaken := site.stackTaken
  have given := site.given
  have own : Owned (reads p) (writes p) 8 (x, 72) := set.own x mem
  have gap := set.gap stackTaken mem
  have hash := set.holds x mem
  have shown : Shown (reads p) 4 (r 6, 36) := given.shown
  have fixed : Fixed (writes p) (r 6, 36) := given.fixed
  have ne : h ≠ x := fun same => by
    subst same
    exact set.gap set.taken mem _ (hits_offset (i := 0) (by decide)) (hits_offset (by decide))
  x_run code' 275
  refine leads_branch (fun same => absurd same ne) fun _ => ?_
  x_run code'
  x_call (leads_order (n := 32) (al := 4) (be := 8) cover.orders) with q out changes order
  have changes : Changes [(r 4 - 4184#64, 4112)] heap out := by region
  have order := order_pushed order (by region) (by region)
  have copies := walk.copies site changes
  have first := walk.call host site (w := q) (by constructor <;> x_fact) changes
  have code' := first.saved.code .setInsert
  x_run code' 275
  refine leads_branch (fun less => ?_) fun noLess => ?_
  · have key := order_less order holds.txid hash.txid k.txid.length_val (key x).txid.length_val
    rw [← signed_toInt] at less
    exact next q _ out first (by x_fact) copies
      (.inl ⟨by x_fact, keyOf_less.mpr (.inl (key.mp less))⟩)
  have mine := holds.vout
  have other : readLE heap (x + 64#64) 4 = (key x).vout.toBitVec.setWidth 64 := by
    have := hash.vout
    rwa [BitVec.add_assoc] at this
  x_run code' 275
  x_call (leads_order (n := 32) (al := 8) (be := 4) cover.orders) with q' fin changes back
  have changes : Changes [(r 4 - 4184#64, 4112)] out fin := by region
  have back := order_pushed back (by region) (by region)
  have copies' := first.copies site changes
  have second := first.call host site (w := q') (by constructor <;> x_fact) changes
  have both (y : Word) (mem : y ∈ t.list) : Copy heap fin y y 72 := fun i lt =>
    (copies' y mem i lt).trans (copies y mem i lt)
  obtain ⟨_, more, equal⟩ := less_iff holds hash first.holds (first.set.holds x mem) order back
  have code' := second.saved.code .setInsert
  x_run code' 275
  refine leads_branch (fun yes => ?_) fun noMore => ?_
  · rw [← signed_toInt] at yes
    exact next _ _ fin second (by x_fact) both (.inr ⟨by x_fact, more yes⟩)
  rw [← signed_toInt] at noLess noMore
  have equal := equal noLess noMore
  x_run code' 275
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine next _ _ fin { second with regs := second.regs.other (by decide) } (by x_fact) both
      (.inr ⟨by x_fact, fun less => ?_⟩)
    exact absurd (congrArg BitVec.toNat yes) (equal.mp less).ne
  x_run code' 275
  refine next _ _ fin { second with regs := ?_ } (by x_fact) both ?_
  · exact (second.regs.other (by decide)).other (by decide)
  have side : k.vout.toBitVec.toNat < (key x).vout.toBitVec.toNat ↔
      k.vout.toNat < (key x).vout.toNat := .rfl
  by_cases less : k.vout.toNat < (key x).vout.toNat
  · exact .inl ⟨by simp only [↓readPut, ite_eq_left (side.mpr less)]; rfl, equal.mpr less⟩
  · exact .inr ⟨by simp only [↓readPut, ite_eq_right (mt side.mp less)]; rfl,
      fun yes => less (equal.mp yes)⟩

end BtcLean.Impl.ISA.X86.Chain
