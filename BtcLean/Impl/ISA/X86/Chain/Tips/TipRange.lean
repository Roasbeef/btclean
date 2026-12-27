import BtcLean.Impl.ISA.RV64.Chain.Tips.TipRange
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.X86.Chain.Tips.RankCompare
import BtcLean.Impl.ISA.X86.Chain.Tips.TipPlace

/-!
  # The place of an entry among the candidate tips in Core on x86-64

  Checked claims:
  * `leads_tipRange`: `equal_range` returns the node of the entry and the node behind it. If the
    set does not have the entry, it returns the first later node twice.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Cutting Enclosed Planted Ranks Shape TipSearch changes_copy
  changes_frozen copy_head copy_trans fixed_copy flag node_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok}
  {h fs k x q a : Word} {t s : Shape} {key : Word → Word} {R : Ranks} {m heap mid : Memory}
  {r u : Nat → Word} {f g : Flags} {xs ys : List Word} {b : Word × Nat}

/-- The registers during the search. -/
private def RangeRegs (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 72#64 ∧ u 5 = r 7 ∧ u 12 = r 6 ∧ Forward u

/-- The memory during the search. -/
private def RangeState (p : Permissions) {ok : Word → Prop} (H : Heap ok) (fs h : Word)
    (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word) (m heap : Memory) :
    Prop :=
  ChainCode p heap ∧ Changes [(r 4 - 168#64, 168)] m heap ∧ Frozen (user p) m heap ∧
    TipSearch (user p) H (r 4 - 168#64, 168) h t key R k (r 6) heap ∧
      readLE heap (r 4) 8 = readLE m (r 4) 8 ∧ readLE heap (r 4 - 8#64) 8 = r 15 ∧
      readLE heap (r 4 - 16#64) 8 = r 14 ∧ readLE heap (r 4 - 24#64) 8 = r 13 ∧
      readLE heap (r 4 - 32#64) 8 = r 12 ∧ readLE heap (r 4 - 40#64) 8 = r 5 ∧
      readLE heap (r 4 - 48#64) 8 = r 3 ∧
      readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- The memory after a comparison. -/
private theorem range_next (host : Host p lib fs) (state : RangeState p H fs h t key R k r m mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168))
    (step : Changes [b] mid heap) (inner : Part b (r 4 - 168#64, 96)) :
    RangeState p H fs h t key R k r m heap ∧ ∀ y ∈ t.list, Copy mid heap y y 40 := by
  obtain ⟨code, changes, frozen, site, back, s15, s14, s13, s12, s5, s3, sg⟩ := state
  replace step : Changes [(r 4 - 168#64, 96)] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inner⟩)
  have part : Part (r 4 - 168#64, 96) (r 4 - 168#64, 168) := .head (by decide)
  have same : Frozen (user p) mid heap :=
    changes_frozen (p := user p) step (by simpa using by region)
  have wide : Changes [(r 4 - 168#64, 168)] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  have guard := fixed_copy (p := user p) same host.guardFixed
  refine ⟨⟨code.frozen same, changes.trans wide, frozen.trans same, site.changed wide,
    by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩,
    fun y mem => changes_copy step ?_⟩
  simpa using (site.gap _ (node_part mem)).mono part

set_option maxRecDepth 65536 in
/-- The search for the first node with the entry in a part of the tree with earlier entries. -/
private theorem lower_walk (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168))
    (state : RangeState p H fs h t key R k r m heap) (tree : Planted heap s x q)
    (inside : ∀ y ∈ s.list, y ∈ t.list) (all : ∀ y ∈ s.list, R.Less (key y) k)
    (regs : RangeRegs r u) (u13 : u 13 = x) (real : x ≠ 0#64) :
    Leads p lib ⟨coreAMD64TipRangeBase + 245#64, u, g, heap, fs⟩
      (Reached (coreAMD64TipRangeBase + 128#64) fs fun v fin =>
        RangeState p H fs h t key R k r m fin ∧ RangeRegs r v ∧ Keeps [3, 14] v u) := by
  induction s generalizing heap u g x q with
  | leaf => exact absurd tree real
  | node red l y s' _ right =>
    obtain ⟨rfl, _, _, _, _, two⟩ := tree
    have ⟨code, _, _, site, _⟩ := state
    have ⟨guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u4, u5, u12, df⟩ := regs
    have mem := inside x (by simp [Shape.list])
    have own : Owned (reads p) (writes p) 8 (x, 40) := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown : Shown (reads p) 8 (r 6, 8) := site.shown
    have value := site.value
    have far := site.far x mem
    have away := site.away
    have code' := code.chain .tipRange
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
      readLE e (r 4 - 80#64) 8 = 4377605#64) ⟨by region, by x_fact⟩ ?_
    clear code' value
    rintro e ⟨push, ret⟩
    obtain ⟨state1, nodesPush⟩ := range_next host state stack push (by region)
    clear push
    have ⟨code, _, _, site, _⟩ := state1
    x_call (leads_rankCompare (one := site.ranks x mem) (two := site.rank)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodesCall⟩ := range_next host state1 stack step (by region)
    have nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40 := fun y mem =>
      copy_trans (nodesCall y mem) (nodesPush y mem)
    clear nodesPush nodesCall step ret code site state1
    replace result : (v 0).setWidth 8 = 1#8 := by
      simpa [all x (by simp [Shape.list]), flag] using result
    have here := nodes x mem
    have two := two.copied fun y mem => copy_head (nodes y (inside y (by
      simp [Shape.list, mem]))) (by decide)
    have code' := state2.1.chain .tipRange
    x_run code' 128 245 304
    rw [result, ite_eq_right (by decide : ¬1#8 = 0#8)]
    x_run code' 128 245
    refine leads_branch (fun none => ?_) fun more => ?_
    · x_run code' 128
      exact reached ⟨state2, ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_keeps⟩
    · refine (right state2 two (fun y mem => inside y (by simp [Shape.list, mem]))
        (fun y mem => all y (by simp [Shape.list, mem])) ⟨by x_fact, by x_fact, by x_fact,
          by x_fact⟩ (by x_fact) more).mono ?_
      rintro ⟨_, w, _, fin, _⟩ ⟨rfl, rfl, last, regs, same⟩
      replace same : Keeps [3, 14] w _ := same
      exact ⟨rfl, rfl, last, regs, (by x_keeps : Keeps [3, 14] w u)⟩

set_option maxRecDepth 65536 in
/-- The search for the first later node in a part of the tree with later entries. -/
private theorem upper_walk (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168))
    (state : RangeState p H fs h t key R k r m heap) (tree : Planted heap s x q)
    (inside : ∀ y ∈ s.list, y ∈ t.list) (all : ∀ y ∈ s.list, R.Less k (key y))
    (regs : RangeRegs r u) (u15 : u 15 = x) (u14 : u 14 = ys.headD h) :
    Leads p lib ⟨coreAMD64TipRangeBase + 192#64, u, g, heap, fs⟩
      (Reached (coreAMD64TipRangeBase + 240#64) fs fun v fin =>
        RangeState p H fs h t key R k r m fin ∧ (∀ y ∈ t.list, Copy heap fin y y 40) ∧
          RangeRegs r v ∧ Keeps [3, 13] v u ∧ v 14 = (s.list ++ ys).headD h) := by
  induction s generalizing heap u g x q ys with
  | leaf =>
    obtain rfl : x = 0#64 := tree
    have ⟨u4, u5, u12, df⟩ := regs
    have code' := state.1.chain .tipRange
    x_run code' 197 240
    exact reached ⟨state, fun _ _ _ _ => rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩,
      by x_keeps, u14⟩
  | node red l y s' left _ =>
    obtain ⟨rfl, real, _, _, one, _⟩ := tree
    have ⟨code, _, _, site, _⟩ := state
    have ⟨guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u4, u5, u12, df⟩ := regs
    have mem := inside x (by simp [Shape.list])
    have own : Owned (reads p) (writes p) 8 (x, 40) := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown : Shown (reads p) 8 (r 6, 8) := site.shown
    have value := site.value
    have far := site.far x mem
    have away := site.away
    have code' := code.chain .tipRange
    x_run code' 197 240
    refine leads_branch (fun none => absurd none real) fun _ => ?_
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
      readLE e (r 4 - 80#64) 8 = 4377557#64) ⟨by region, by x_fact⟩ ?_
    clear code' value
    rintro e ⟨push, ret⟩
    obtain ⟨state1, nodesPush⟩ := range_next host state stack push (by region)
    clear push
    have ⟨code, _, _, site, _⟩ := state1
    x_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodesCall⟩ := range_next host state1 stack step (by region)
    have nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40 := fun y mem =>
      copy_trans (nodesCall y mem) (nodesPush y mem)
    clear nodesPush nodesCall step ret code site state1
    replace result : (v 0).setWidth 8 = 1#8 := by
      simpa [all x (by simp [Shape.list]), flag] using result
    have here := nodes x mem
    have one := one.copied fun y mem => copy_head (nodes y (inside y (by
      simp [Shape.list, mem]))) (by decide)
    have code' := state2.1.chain .tipRange
    x_run code' 225 288
    rw [result, ite_eq_right (by decide : ¬1#8 = 0#8)]
    x_run code' 192
    refine (left (ys := x :: (s'.list ++ ys)) state2 one (fun y mem => inside y (by
      simp [Shape.list, mem])) (fun y mem => all y (by simp [Shape.list, mem]))
        ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)
          (by rw [List.headD_cons]; x_fact)).mono ?_
    rintro ⟨_, w, _, fin, _⟩ ⟨rfl, rfl, last, more, regs, same, final⟩
    replace same : Keeps [3, 13] w _ := same
    exact ⟨rfl, rfl, last, fun y mem => copy_trans (more y mem) (nodes y mem), regs,
      (by x_keeps : Keeps [3, 13] w u), by simpa [Shape.list] using final⟩

/-- What the search has found when it returns: the bounds are in RBX and R14. -/
private def RangeDone (p : Permissions) {ok : Word → Prop} (H : Heap ok) (fs h : Word)
    (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word) (m : Memory)
    (v : Nat → Word) (fin : Memory) : Prop :=
  RangeState p H fs h t key R k r m fin ∧ (v 4 = r 4 - 72#64 ∧ Forward v) ∧
    Enclosed R h t key k (v 3) (v 14)

set_option maxRecDepth 65536 in
/-- The search down the tree. -/
private theorem range_walk (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (state : RangeState p H fs h t key R k r m heap) (tree : Planted heap s x q)
    (cut : Cutting t (fun x => R.Less (key x) k) (fun x => R.Less k (key x)) xs s.list ys)
    (regs : RangeRegs r u) (real : x ≠ 0#64) (u3 : u 3 = x) (u14 : u 14 = ys.headD h) :
    Leads p lib ⟨coreAMD64TipRangeBase + 73#64, u, g, heap, fs⟩
      (Reached (coreAMD64TipRangeBase + 128#64) fs (RangeDone p H fs h t key R k r m)) := by
  induction s generalizing heap u g x q xs ys with
  | leaf => exact absurd tree real
  | node red l y s' left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have ⟨code, _, _, site, _⟩ := state
    have ⟨guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u4, u5, u12, df⟩ := regs
    have mem : x ∈ t.list := by simp [cut.order, Shape.list]
    have own : Owned (reads p) (writes p) 8 (x, 40) := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown : Shown (reads p) 8 (r 6, 8) := site.shown
    have value := site.value
    have far := site.far x mem
    have away := site.away
    have code' := code.chain .tipRange
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
      readLE e (r 4 - 80#64) 8 = 4377433#64) ⟨by region, by x_fact⟩ ?_
    clear code' value
    rintro e ⟨push, ret⟩
    obtain ⟨state1, nodesPush⟩ := range_next host state stack push (by region)
    clear push
    have ⟨code, _, _, site, _⟩ := state1
    x_call (leads_rankCompare (one := site.ranks x mem) (two := site.rank)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodesCall⟩ := range_next host state1 stack step (by region)
    have nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40 := fun y mem =>
      copy_trans (nodesCall y mem) (nodesPush y mem)
    clear nodesPush nodesCall step ret code site state1
    have here := nodes x mem
    have code' := state2.1.chain .tipRange
    have around {s : Shape} {b : Word} (part : Planted heap s b x)
        (inside : ∀ y ∈ s.list, y ∈ t.list) : Planted heap2 s b x :=
      part.copied fun y mem => copy_head (nodes y (inside y mem)) (by decide)
    by_cases less : R.Less (key x) k
    · replace result : (v 0).setWidth 8 = 1#8 := by simpa [less, flag] using result
      have next := cut.right sorted (fun h k => R.less_trans h k) less
      have two := around two fun y mem => by simp [cut.order, Shape.list, mem]
      x_run code' 64 73 125
      rw [result]
      simp only [ite_eq_right (by decide : ¬1#8 = 0#8)]
      x_run code' 73 125
      refine leads_branch (fun none => ?_) fun more => ?_
      · x_run code' 128
        rw [two.none none] at next
        refine reached ⟨state2, ⟨by x_fact, by x_fact⟩, _, [], ys,
          next.order, ?_, ?_, next.low, next.high, .inl rfl⟩
        all_goals
          change _ = ys.headD h
          x_fact
      · exact right state2 two next ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ more
          (by x_fact) (by x_fact)
    replace result : (v 0).setWidth 8 = 0#8 := by simpa [less, flag] using result
    x_run code' 64 93
    rw [result, ite_eq_left rfl]
    have ⟨code, _, _, site, _⟩ := state2
    have name := site.nodes.holds x mem
    have value := site.value
    have code' := code.chain .tipRange
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap2 e ∧
      readLE e (r 4 - 80#64) 8 = 4377453#64) ⟨by region, by x_fact⟩ ?_
    clear code' value
    rintro e2 ⟨push, ret⟩
    obtain ⟨state3, nodesPush⟩ := range_next host state2 stack push (by region)
    clear push
    have ⟨code, _, _, site, _⟩ := state3
    x_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
      code.uint with w heap3 step result
    obtain ⟨state4, nodesCall⟩ := range_next host state3 stack step (by region)
    have nodes3 : ∀ y ∈ t.list, Copy heap2 heap3 y y 40 := fun y mem =>
      copy_trans (nodesCall y mem) (nodesPush y mem)
    clear nodesPush nodesCall step ret code site state3
    have here3 := nodes3 x mem
    have code' := state4.1.chain .tipRange
    replace around {s : Shape} {b : Word} (part : Planted heap s b x)
        (inside : ∀ y ∈ s.list, y ∈ t.list) : Planted heap3 s b x :=
      (around part inside).copied fun y mem => copy_head (nodes3 y (inside y mem)) (by decide)
    by_cases more : R.Less k (key x)
    · replace result : (w 0).setWidth 8 = 1#8 := by simpa [more, flag] using result
      have next := cut.left sorted (fun h k => R.less_trans k h) more
      have one := around one fun y mem => by simp [cut.order, Shape.list, mem]
      x_run code' 73 113 125 176
      rw [result, ite_eq_right (by decide : ¬1#8 = 0#8)]
      x_run code' 73 125
      refine leads_branch (fun none => ?_) fun more => ?_
      · x_run code' 128
        rw [one.none none] at next
        refine reached ⟨state4, ⟨by x_fact, by x_fact⟩, _, [], _,
          next.order, ?_, ?_, next.low, next.high, .inl rfl⟩
        all_goals
          change _ = x
          x_fact
      · exact left state4 one next ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ more
          (by x_fact) (by rw [List.headD_cons]; x_fact)
    replace result : (w 0).setWidth 8 = 0#8 := by simpa [more, flag] using result
    have same := R.less_same less more
    x_run code' 73 113 125 176
    rw [result, ite_eq_left rfl]
    x_run code' 192
    have order : t.list = (xs ++ l.list) ++ x :: (s'.list ++ ys) := by
      simp [cut.order, Shape.list]
    have split := sorted
    rw [order] at split
    obtain ⟨_, after, before⟩ := List.pairwise_append.mp split
    have high := (List.pairwise_cons.mp after).1
    have low (y : Word) (mem : y ∈ xs ++ l.list) : R.Less (key y) k :=
      same ▸ before y mem x (.head _)
    replace high (y : Word) (mem : y ∈ s'.list ++ ys) : R.Less k (key y) := same ▸ high y mem
    refine from_there (upper_walk (ys := ys) host stack state4 (around two fun y mem => by
      simp [order, mem]) (fun y mem => by simp [order, mem])
        (fun y mem => high y (List.mem_append_left _ mem))
          ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact)) ?_
    rintro v4 g4 heap4 ⟨state5, nodes4, regs4, kept4, final⟩
    have ⟨v4_4, v4_5, v4_12, df4⟩ := regs4
    have v13 : v4 13 = readLE heap3 (x + 16#64) 8 := by x_fact
    have v3 : v4 3 = x := by x_fact
    have code' := state5.1.chain .tipRange
    have found (w : Nat → Word) (w3 : w 3 = x) (w14 : w 14 = v4 14) :
        Enclosed R h t key k (w 3) (w 14) := by
      rw [w3, w14, final]
      exact ⟨xs ++ l.list, [x], s'.list ++ ys, order, rfl, rfl, low, high, .inr ⟨rfl, same⟩⟩
    x_run code' 128 245
    refine leads_branch (fun none => ?_) fun child => ?_
    · exact reached ⟨state5, ⟨by x_fact, by x_fact⟩, found _ (by x_fact) (by x_fact)⟩
    · have one := (around one fun y mem => by simp [order, mem]).copied fun y mem =>
        copy_head (nodes4 y (by simp [order, mem])) (by decide)
      refine from_there (lower_walk host stack state5 one (fun y mem => by simp [order, mem])
        (fun y mem => low y (List.mem_append_right _ mem))
          ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) child) ?_
      rintro v5 g5 heap5 ⟨state6, regs6, kept6⟩
      exact reached ⟨state6, ⟨regs6.1, regs6.2.2.2⟩, found _ (by x_fact) (by x_fact)⟩

set_option maxRecDepth 65536 in
/-- `equal_range` searches the entry with its address at RSI in the set at RDI. It returns the
node with the entry and the node behind it, or the first later node twice. -/
theorem leads_tipRange {sp : Word} (host : Host p lib fs) (code : ChainCode p m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168)) (top : Shown (reads p) 8 (r 4, 8))
    (site : TipSearch (user p) H (sp - 168#64, 168) h t key R k a m)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y)) (r4 : r 4 = sp)
    (r7 : r 7 + 8#64 = h) (r6 : r 6 = a) :
    Leads p lib ⟨coreAMD64TipRangeBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64TipRangeBase, r, f, m, fs⟩ [(r 4 - 168#64, 168)] fun q _ =>
        Enclosed R h t key k (q 0) (q 2)) := by
  subst r4 r7 r6
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipRange
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := site.nodes.object
  have off := site.gap (r 7 + 8#64, 40) (.head _)
  x_run code' 47 125
  refine leads_pause (known := fun heap => Changes [(r 4 - 72#64, 72)] m heap ∧
    readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8 ∧ ChainCode p heap)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, code⟩ ?_
  clear code code'
  rintro heap ⟨step, back, s15, s14, s13, s12, s5, s3, sg, code⟩
  have frame : Part (r 4 - 72#64, 72) (r 4 - 168#64, 168) := by region
  have same : Frozen (user p) m heap :=
    changes_frozen (p := user p) step (by simpa using by region)
  have fixed := fixed_copy (p := user p) same guardFixed
  have wide : Changes [(r 4 - 168#64, 168)] m heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩)
  have now := site.changed wide
  have state : RangeState p H fs (r 7 + 8#64) t key R k r m heap := ⟨code, wide, same, now, back,
    s15, s14, s13, s12, s5, s3, by x_fact⟩
  have tree := now.nodes.tree.tree
  have root : readLE heap (r 7 + 16#64) 8 = readLE m (r 7 + 16#64) 8 := by x_fact
  have code' := state.1.chain .tipRange
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  have close (v : Nat → Word) (g : Flags) (fin : Memory)
      (done : RangeDone p H fs (r 7 + 8#64) t key R k r m v fin) :
      Leads p lib ⟨coreAMD64TipRangeBase + 128#64, v, g, fin, fs⟩
        (Returned saved ⟨coreAMD64TipRangeBase, r, f, m, fs⟩ [(r 4 - 168#64, 168)] fun q _ =>
          Enclosed R (r 7 + 8#64) t key k (q 0) (q 2)) := by
    obtain ⟨⟨code, changes, _, _, back, s15, s14, s13, s12, s5, s3, sg⟩,
      ⟨v4, df⟩, found⟩ := done
    have code' := code.chain .tipRange
    x_run code'
    x_run code'
    x_return
    convert found using 1
  refine leads_branch (fun none => ?_) fun more => ?_
  · have empty := tree.none none
    x_run code' 128
    refine close _ _ _ ⟨state, ⟨by x_fact, by x_fact⟩, [], [], [],
      empty, ?_, ?_, by simp, by simp, .inl rfl⟩
    all_goals
      change _ = r 7 + 8#64
      x_fact
  · x_run code' 73
    refine from_there (range_walk (xs := []) (ys := []) host stack sorted state tree
      ⟨by simp, by simp, by simp⟩ ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ more (by x_fact)
        (by change _ = r 7 + 8#64; x_fact)) ?_
    rintro v g fin done
    exact close v g fin done

end BtcLean.Impl.ISA.X86.Chain
