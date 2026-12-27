import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Distinct
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.Tips.Cutting
import BtcLean.Impl.ISA.RV64.Chain.Tips.RankCompare
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipSearch
import BtcLean.Impl.ISA.RV64.Chain.TreeNext

/-!
  # The place of an entry among the candidate tips in Core on RV64

  Checked claims:
  * `leads_tipRange`: `equal_range` returns the node of the entry and the node behind it. If the
    set does not have the entry, it returns the first later node twice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok}
  {h cell k x q a b : Word} {t s : Shape} {key : Word → Word} {R : Ranks} {m heap mid : Memory}
  {r u : Nat → Word} {xs ys : List Word}

/-- The nodes `a` and `b` enclose the entry `k`. A node with the entry is at `a`. The node at
`b` is the next one, or the header behind the last node. -/
def Enclosed (R : Ranks) (h : Word) (t : Shape) (key : Word → Word) (k a b : Word) : Prop :=
  ∃ xs zs ys, t.list = xs ++ (zs ++ ys) ∧ a = (zs ++ ys).headD h ∧ b = ys.headD h ∧
    (∀ x ∈ xs, R.Less (key x) k) ∧ (∀ x ∈ ys, R.Less k (key x)) ∧
      (zs = [] ∨ zs = [a] ∧ key a = k)

/-- The registers during the search. -/
private def RangeRegs (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 96#64 ∧ u 18 = r 11 ∧ u 21 = cell ∧ Keeps [3, 4, 23, 24, 25, 26, 27] u r

/-- The memory during the search. -/
private def RangeState (p : Permissions) (lib : Library) {ok : Word → Prop} (H : Heap ok)
    (cell h : Word) (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word)
    (m heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧ Changes [(r 2 - 192#64, 192)] m heap ∧
    Frozen p m heap ∧ TipSearch p H (r 2 - 192#64, 192) h t key R k (r 11) heap ∧
      readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
      readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
      readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
      readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
      readLE heap (r 2 - 72#64) 8 = readLE heap cell 8

/-- The memory after a comparison. -/
private theorem range_next (state : RangeState p lib H cell h t key R k r m mid)
    (stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192))
    (step : Changes [(r 2 - 96#64 - 96#64, 96)] mid heap) :
    RangeState p lib H cell h t key R k r m heap ∧ ∀ y ∈ t.list, Copy mid heap y y 40 := by
  obtain ⟨host, code, changes, frozen, site, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := state
  have part : Part (r 2 - 96#64 - 96#64, 96) (r 2 - 192#64, 192) := by region
  have same : Frozen p mid heap := changes_frozen step (by simpa using by region)
  have wide : Changes [(r 2 - 192#64, 192)] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  have guard : Copy mid heap cell cell 8 := fixed_copy same host.guardFixed
  refine ⟨⟨host.frozen same, code.frozen same, changes.trans wide, frozen.trans same,
    site.changed wide, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact⟩, fun y mem => changes_copy step ?_⟩
  simpa using (site.gap _ (node_part mem)).mono part

/-- The registers that the last two loops keep. -/
local notation "calm" => [2, 3, 4, 8, 9, 18, 21, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- The search for the first node with the entry in a part of the tree with earlier entries. -/
private theorem lower_walk
    (stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192))
    (state : RangeState p lib H cell h t key R k r m heap) (tree : Planted heap s x q)
    (inside : ∀ y ∈ s.list, y ∈ t.list) (all : ∀ y ∈ s.list, R.Less (key y) k)
    (regs : RangeRegs cell r u) (u20 : u 20 = x) :
    Leads p lib ⟨coreRV64TipRangeBase + 140#64, u, heap⟩
      (Reached (coreRV64TipRangeBase + 174#64) fun v fin =>
        RangeState p lib H cell h t key R k r m fin ∧ (∀ y ∈ t.list, Copy heap fin y y 40) ∧
          Keeps (19 :: 22 :: calm) v u) := by
  induction s generalizing heap u x q with
  | leaf =>
    obtain rfl : x = 0#64 := tree
    have code' := state.2.1.chain .tipRange
    rv_run code' 174
    exact reached ⟨state, fun _ _ _ _ => rfl, by rv_keeps⟩
  | node red l y s' _ right =>
    obtain ⟨rfl, real, _, _, _, two⟩ := tree
    have ⟨host, code, changes, frozen, site, _⟩ := state
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u2, u18, u21, kept⟩ := regs
    have mem := inside x (by simp [Shape.list])
    have own := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown := site.shown
    have value := site.value
    have code' := code.chain .tipRange
    rv_run code' 174
    rw [ite_eq_right real]
    rv_run code' 174
    have far := site.far x mem
    have away := site.away
    rv_call (leads_rankCompare (one := site.ranks x mem) (two := site.rank)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodes⟩ := range_next state stack step
    rw [decide_eq_true (all x (by simp [Shape.list]))] at result
    have here := nodes x mem
    have code' := state2.2.1.chain .tipRange
    rv_run code' 140
    rv_run code' 140
    refine (right state2 (two.copied fun y mem => copy_head (nodes y (inside y (by
      simp [Shape.list, mem]))) (by decide)) (fun y mem => inside y (by simp [Shape.list, mem]))
      (fun y mem => all y (by simp [Shape.list, mem])) ⟨by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ (by rv_fact)).mono ?_
    rintro ⟨_, w, fin⟩ ⟨rfl, last, more, same⟩
    replace same : Keeps (19 :: 22 :: calm) w _ := same
    exact ⟨rfl, last, fun y mem => copy_trans (more y mem) (nodes y mem),
      (by rv_keeps : Keeps (19 :: 22 :: calm) w u)⟩

set_option maxRecDepth 65536 in
/-- The search for the first later node in a part of the tree with later entries. -/
private theorem upper_walk
    (stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192))
    (state : RangeState p lib H cell h t key R k r m heap) (tree : Planted heap s x q)
    (inside : ∀ y ∈ s.list, y ∈ t.list) (all : ∀ y ∈ s.list, R.Less k (key y))
    (regs : RangeRegs cell r u) (u19 : u 19 = x) (u22 : u 22 = ys.headD h) :
    Leads p lib ⟨coreRV64TipRangeBase + 174#64, u, heap⟩
      (Reached (coreRV64TipRangeBase + 70#64) fun v fin =>
        RangeState p lib H cell h t key R k r m fin ∧ Keeps calm v u ∧
          v 22 = (s.list ++ ys).headD h) := by
  induction s generalizing heap u x q ys with
  | leaf =>
    obtain rfl : x = 0#64 := tree
    have code' := state.2.1.chain .tipRange
    rv_run code' 70
    exact reached ⟨state, by rv_keeps, u22⟩
  | node red l y s' left _ =>
    obtain ⟨rfl, real, _, _, one, _⟩ := tree
    have ⟨host, code, changes, frozen, site, _⟩ := state
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u2, u18, u21, kept⟩ := regs
    have mem := inside x (by simp [Shape.list])
    have own := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown := site.shown
    have value := site.value
    have code' := code.chain .tipRange
    rv_run code' 70
    rw [ite_eq_right real]
    rv_run code' 70
    have far := site.far x mem
    have away := site.away
    rv_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodes⟩ := range_next state stack step
    rw [decide_eq_true (all x (by simp [Shape.list]))] at result
    have here := nodes x mem
    have code' := state2.2.1.chain .tipRange
    rv_run code' 174
    rv_run code' 174
    refine (left (ys := x :: (s'.list ++ ys)) state2 (one.copied fun y mem => copy_head
      (nodes y (inside y (by simp [Shape.list, mem]))) (by decide))
      (fun y mem => inside y (by simp [Shape.list, mem]))
      (fun y mem => all y (by simp [Shape.list, mem])) ⟨by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ (by rv_fact) (by rw [List.headD_cons]; rv_fact)).mono ?_
    rintro ⟨_, w, fin⟩ ⟨rfl, last, same, final⟩
    replace same : Keeps calm w _ := same
    exact ⟨rfl, last, (by rv_keeps : Keeps calm w u), by simpa [Shape.list] using final⟩

/-- What the search has found when it returns: the bounds are in the registers 8 and 22. -/
private def RangeDone (p : Permissions) (lib : Library) {ok : Word → Prop} (H : Heap ok)
    (cell h : Word) (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word)
    (m : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  RangeState p lib H cell h t key R k r m fin ∧ (v 2 = r 2 - 96#64 ∧ v 21 = cell ∧
    Keeps [3, 4, 23, 24, 25, 26, 27] v r) ∧ Enclosed R h t key k (v 8) (v 22)

set_option maxRecDepth 65536 in
/-- The search down the tree. -/
private theorem range_walk
    (stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (state : RangeState p lib H cell h t key R k r m heap) (tree : Planted heap s x q)
    (cut : Cutting t (fun x => R.Less (key x) k) (fun x => R.Less k (key x)) xs s.list ys)
    (regs : RangeRegs cell r u) (real : x ≠ 0#64) (u8 : u 8 = x) (u22 : u 22 = ys.headD h) :
    Leads p lib ⟨coreRV64TipRangeBase + 46#64, u, heap⟩
      (Reached (coreRV64TipRangeBase + 70#64) (RangeDone p lib H cell h t key R k r m)) := by
  induction s generalizing heap u x q xs ys with
  | leaf => exact absurd tree real
  | node red l y s' left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have ⟨host, code, changes, frozen, site, _⟩ := state
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u2, u18, u21, kept⟩ := regs
    have mem : x ∈ t.list := by simp [cut.order, Shape.list]
    have own := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown := site.shown
    have value := site.value
    have far := site.far x mem
    have away := site.away
    have code' := code.chain .tipRange
    rv_run code' 70
    rv_call (leads_rankCompare (one := site.ranks x mem) (two := site.rank)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodes⟩ := range_next state stack step
    have here := nodes x mem
    have code' := state2.2.1.chain .tipRange
    have around {s : Shape} {b : Word} (part : Planted heap s b x)
        (inside : ∀ y ∈ s.list, y ∈ t.list) : Planted heap2 s b x :=
      part.copied fun y mem => copy_head (nodes y (inside y mem)) (by decide)
    by_cases less : R.Less (key x) k
    · rw [decide_eq_true less] at result
      have next := cut.right sorted (fun h k => R.less_trans h k) less
      have two := around two fun y mem => by simp [cut.order, Shape.list, mem]
      rv_run code' 46 68 106
      rv_run code' 46 68 106
      refine leads_branch (fun none => ?_) fun more => ?_
      · rv_run code' 70
        rw [two.none none] at next
        refine reached ⟨state2, ⟨by rv_fact, by rv_fact, by rv_keeps⟩, _, [], ys,
          next.order, ?_, ?_, next.low, next.high, .inl rfl⟩
        all_goals
          change _ = ys.headD h
          rv_fact
      · exact right state2 two next ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ more
          (by rv_fact) (by rv_fact)
    rw [decide_eq_false less] at result
    rv_run code' 106
    have ⟨host, code, _, _, site, _⟩ := state2
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have shown := site.shown
    have value := site.value
    have name := site.nodes.holds x mem
    rv_run code' 70
    rv_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
      code.uint with w heap3 step3 result3
    obtain ⟨state3, nodes3⟩ := range_next state2 stack step3
    have here3 := nodes3 x mem
    have code' := state3.2.1.chain .tipRange
    replace around {s : Shape} {b : Word} (part : Planted heap s b x)
        (inside : ∀ y ∈ s.list, y ∈ t.list) : Planted heap3 s b x :=
      (around part inside).copied fun y mem => copy_head (nodes3 y (inside y mem)) (by decide)
    by_cases more : R.Less k (key x)
    · rw [decide_eq_true more] at result3
      have next := cut.left sorted (fun h k => R.less_trans k h) more
      have one := around one fun y mem => by simp [cut.order, Shape.list, mem]
      rv_run code' 46 68 132
      rv_run code' 46 68 132
      refine leads_branch (fun none => ?_) fun more => ?_
      · rv_run code' 70
        rw [one.none none] at next
        refine reached ⟨state3, ⟨by rv_fact, by rv_fact, by rv_keeps⟩, _, [], _,
          next.order, ?_, ?_, next.low, next.high, .inl rfl⟩
        all_goals
          change _ = x
          rv_fact
      · exact left state3 one next ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ more
          (by rv_fact) (by rw [List.headD_cons]; rv_fact)
    rw [decide_eq_false more] at result3
    have same := R.less_same less more
    rv_run code' 132
    rv_run code' 140
    have order : t.list = (xs ++ l.list) ++ x :: (s'.list ++ ys) := by
      simp [cut.order, Shape.list]
    have split := sorted
    rw [order] at split
    obtain ⟨_, after, before⟩ := List.pairwise_append.mp split
    have high := (List.pairwise_cons.mp after).1
    have low (y : Word) (mem : y ∈ xs ++ l.list) : R.Less (key y) k :=
      same ▸ before y mem x (.head _)
    replace high (y : Word) (mem : y ∈ s'.list ++ ys) : R.Less k (key y) := same ▸ high y mem
    refine (lower_walk stack state3 (around one fun y mem => by simp [order, mem])
      (fun y mem => by simp [order, mem]) (fun y mem => low y (List.mem_append_right _ mem))
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)).bind ?_
    rintro ⟨_, v4, heap4⟩ ⟨rfl, state4, nodes4, kept4⟩
    replace kept4 : Keeps _ v4 _ := kept4
    dsimp only at state4 nodes4 ⊢
    refine (upper_walk (ys := ys) stack state4 ((around two fun y mem => by
      simp [order, mem]).copied fun y mem => copy_head
        (nodes4 y (by simp [order, mem])) (by decide))
      (fun y mem => by simp [order, mem]) (fun y mem => high y (List.mem_append_left _ mem))
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)).mono ?_
    rintro ⟨_, v5, fin⟩ ⟨rfl, state5, kept5, final⟩
    replace kept5 : Keeps _ v5 _ := kept5
    dsimp only at state5 final
    have v8 : v5 8 = x := by rv_fact
    refine ⟨rfl, state5, ⟨by rv_fact, by rv_fact,
      (by rv_keeps : Keeps _ v5 r)⟩, _, [x], _, order, v8, final, low, high, .inr ⟨?_, ?_⟩⟩
    · rw [show State.regs ⟨_, v5, fin⟩ 8 = x from v8]
    · exact (congrArg key v8).trans same

set_option maxRecDepth 65536 in
/-- `equal_range` searches the entry with its address at A1 in the set at A0. It returns the node
with the entry and the node behind it, or the first later node twice. -/
theorem leads_tipRange {sp : Word} (host : Host p lib cell m) (code : ChainCode p m)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192))
    (site : TipSearch p H (sp - 192#64, 192) h t key R k a m)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y)) (r2 : r 2 = sp)
    (r10 : r 10 + 8#64 = h) (r11 : r 11 = a) :
    Leads p lib ⟨coreRV64TipRangeBase, r, m⟩
      (Returned ⟨coreRV64TipRangeBase, r, m⟩ [(r 2 - 192#64, 192)] fun q _ =>
        Enclosed R h t key k (q 10) (q 11)) := by
  subst r2 r10 r11
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipRange
  have object := site.nodes.object
  have off := site.gap (r 10 + 8#64, 40) (.head _)
  rv_run code'
  refine leads_pause (known := fun heap => Changes [(r 2 - 96#64, 96)] m heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = readLE m cell 8 ∧ Host p lib cell heap ∧ ChainCode p heap)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, host, code⟩ ?_
  rintro heap ⟨step, s1, s8, s9, s18, s19, s20, s21, s22, sg, host, code⟩
  have frame : Part (r 2 - 96#64, 96) (r 2 - 192#64, 192) := by region
  have same : Frozen p m heap := changes_frozen step (by simpa using by region)
  have guardCopy : Copy m heap cell cell 8 := fixed_copy same guardFixed
  have wide : Changes [(r 2 - 192#64, 192)] m heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩)
  have now := site.changed wide
  have state : RangeState p lib H cell (r 10 + 8#64) t key R k r m heap := ⟨host, code, wide,
    same, now, s1, s8, s9, s18, s19, s20, s21, s22, by rv_fact⟩
  have tree := now.nodes.tree.tree
  have root : readLE heap (r 10 + 16#64) 8 = readLE m (r 10 + 16#64) 8 := by rv_fact
  have code' := state.2.1.chain .tipRange
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  have close (v : Nat → Word) (fin : Memory)
      (done : RangeDone p lib H cell (r 10 + 8#64) t key R k r m v fin) :
      Leads p lib ⟨coreRV64TipRangeBase + 70#64, v, fin⟩
        (Returned ⟨coreRV64TipRangeBase, r, m⟩ [(r 2 - 192#64, 192)] fun q _ =>
          Enclosed R (r 10 + 8#64) t key k (q 10) (q 11)) := by
    obtain ⟨⟨host, code, changes, _, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩,
      ⟨v2, v21, kept⟩, found⟩ := done
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have code' := code.chain .tipRange
    rv_run code'
    rv_run code'
    rv_return
    convert found using 1
  refine leads_branch (fun none => ?_) fun more => ?_
  · have empty := tree.none none
    rv_run code' 70
    refine close _ _ ⟨state, ⟨by rv_fact, by rv_fact, by rv_keeps⟩, [], [], [],
      empty, ?_, ?_, by simp, by simp, .inl rfl⟩
    all_goals
      change _ = r 10 + 8#64
      rv_fact
  · rv_run code' 46
    refine (range_walk (xs := []) (ys := []) stack sorted state tree ⟨by simp, by simp, by simp⟩
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ more (by rv_fact)
      (by change _ = r 10 + 8#64; rv_fact)).bind ?_
    rintro ⟨_, v, fin⟩ ⟨rfl, done⟩
    exact close v fin done

end BtcLean.Impl.ISA.RV64.Chain
