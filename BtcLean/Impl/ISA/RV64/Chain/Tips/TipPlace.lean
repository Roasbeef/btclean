import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Distinct
import BtcLean.Impl.ISA.RV64.Chain.IndexSet
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.Tips.Cutting
import BtcLean.Impl.ISA.RV64.Chain.Tips.RankCompare
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipSearch
import BtcLean.Impl.ISA.RV64.Chain.TreeBack

/-!
  # The place of a new candidate tip in Core on RV64

  Checked claims:
  * `leads_tipPlace`: `_M_get_insert_unique_pos` tells whether the set of candidate tips has the
    entry. If not, it returns a node with a free place for the new one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok}
  {h cell k x y q a j : Word} {t s : Shape} {key : Word → Word} {R : Ranks}
  {m heap mid : Memory} {r u w : Nat → Word} {xs ys : List Word}

/-- The node `y` has a free place between the nodes `xs` and `ys`, or it is the header of an
empty set. The free place is on the left if the flag is one. -/
def TipSpot (R : Ranks) (t : Shape) (h : Word) (key : Word → Word) (k y b : Word)
    (xs ys : List Word) (m : Memory) : Prop :=
  t.list = xs ++ ys ∧ (∀ x ∈ xs, R.Less (key x) k) ∧ (∀ x ∈ ys, R.Less k (key x)) ∧
    Side t h y b xs ys m

/-- The memory during the search. -/
private def PlaceState (p : Permissions) (lib : Library) {ok : Word → Prop} (H : Heap ok)
    (cell h : Word) (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word)
    (m heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧ Changes [(r 2 - 176#64, 176)] m heap ∧
    Frozen p m heap ∧ TipSearch p H (r 2 - 176#64, 176) h t key R k (r 11) heap ∧
      readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
      readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
      readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
      readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

/-- The registers during the search. -/
private def PlaceRegs (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 80#64 ∧ u 9 = r 10 ∧ u 18 = r 11 ∧ u 19 = cell ∧
    Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

/-- The memory after a comparison. -/
private theorem place_next (state : PlaceState p lib H cell h t key R k r m mid)
    (stack : Owned p.readable p.writable 16 (r 2 - 176#64, 176))
    (step : Changes [(r 2 - 80#64 - 96#64, 96)] mid heap) :
    PlaceState p lib H cell h t key R k r m heap ∧ ∀ y ∈ t.list, Copy mid heap y y 40 := by
  obtain ⟨host, code, changes, frozen, site, s1, s8, s9, s18, s19, s20, sg⟩ := state
  have part : Part (r 2 - 80#64 - 96#64, 96) (r 2 - 176#64, 176) := by region
  have same : Frozen p mid heap := changes_frozen step (by simpa using by region)
  have wide : Changes [(r 2 - 176#64, 176)] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  have guard : Copy mid heap cell cell 8 := fixed_copy same host.guardFixed
  refine ⟨⟨host.frozen same, code.frozen same, changes.trans wide, frozen.trans same,
    site.changed wide, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact⟩, fun y mem => changes_copy step ?_⟩
  simpa using (site.gap _ (node_part mem)).mono part

/-- The end of the walk. S0 is a node with a free place, A0 tells whether the place is the left
one. -/
private def PlaceFound (p : Permissions) (lib : Library) {ok : Word → Prop} (H : Heap ok)
    (cell h : Word) (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word)
    (m : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  PlaceState p lib H cell h t key R k r m fin ∧ PlaceRegs cell r v ∧
    ∃ xs ys, Cutting t (fun x => ¬R.Less k (key x)) (fun x => R.Less k (key x)) xs [] ys ∧
      (v 10 = 1#64 ∧ ys.head? = some (v 8) ∧ readLE fin (v 8 + 16#64) 8 = 0#64 ∨
        v 10 = 0#64 ∧ xs.getLast? = some (v 8) ∧ readLE fin (v 8 + 24#64) 8 = 0#64)

set_option maxRecDepth 65536 in
/-- The walk from a node. Its address is in A5, or in S0 at the first node. -/
private theorem place_walk
    (stack : Owned p.readable p.writable 16 (r 2 - 176#64, 176))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (state : PlaceState p lib H cell h t key R k r m heap) (tree : Planted heap s x q)
    (cut : Cutting t (fun x => ¬R.Less k (key x)) (fun x => R.Less k (key x)) xs s.list ys)
    (regs : PlaceRegs cell r u) (real : x ≠ 0#64) :
    (u 15 = x → Leads p lib ⟨coreRV64TipPlaceBase + 60#64, u, heap⟩
      (Reached (coreRV64TipPlaceBase + 84#64) (PlaceFound p lib H cell h t key R k r m))) ∧
    (u 8 = x → Leads p lib ⟨coreRV64TipPlaceBase + 38#64, u, heap⟩
      (Reached (coreRV64TipPlaceBase + 84#64) (PlaceFound p lib H cell h t key R k r m))) := by
  induction s generalizing heap u x q xs ys with
  | leaf => exact absurd tree real
  | node red l y s' left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have ⟨host, code, changes, frozen, site, _⟩ := state
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u2, u9, u18, u19, kept⟩ := regs
    have mem : x ∈ t.list := by simp [cut.order, Shape.list]
    have own := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown := site.shown
    have value := site.value
    have far := site.far x mem
    have away := site.away
    have goLeft {v : Nat → Word} {heap2 : Memory} (regs2 : PlaceRegs cell r v)
        (state2 : PlaceState p lib H cell h t key R k r m heap2)
        (nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40) (v8 : v 8 = x) (v10 : v 10 = 1#64)
        (less : R.Less k (key x)) : Leads p lib ⟨coreRV64TipPlaceBase + 56#64, v, heap2⟩
        (Reached (coreRV64TipPlaceBase + 84#64) (PlaceFound p lib H cell h t key R k r m)) := by
      have next := cut.left sorted (fun h k => R.less_trans k h) less
      have one := one.copied fun y mem => copy_head (nodes y (by
        simp [cut.order, Shape.list, mem])) (by decide)
      have here := nodes x mem
      have code' := state2.2.1.chain .tipPlace
      have ⟨v2, v9, v18, v19, kept⟩ := regs2
      rv_run code' 60 84
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rw [one.none zero] at next
        have free : readLE heap2 (x + 16#64) 8 = 0#64 := by rv_fact
        refine reached ⟨state2, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩,
          xs, _, next, .inl ⟨by rv_fact, ?_, ?_⟩⟩
        · change some x = some (v 8)
          rw [v8]
        · change readLE heap2 (v 8 + 16#64) 8 = 0#64
          rwa [v8]
      · exact (left state2 one next ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_keeps⟩ child).1 (by rv_fact)
    have goRight {v : Nat → Word} {heap2 : Memory} (regs2 : PlaceRegs cell r v)
        (state2 : PlaceState p lib H cell h t key R k r m heap2)
        (nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40) (v8 : v 8 = x) (v10 : v 10 = 0#64)
        (more : ¬R.Less k (key x)) : Leads p lib ⟨coreRV64TipPlaceBase + 80#64, v, heap2⟩
        (Reached (coreRV64TipPlaceBase + 84#64) (PlaceFound p lib H cell h t key R k r m)) := by
      have next := cut.right sorted (fun h k l => k (R.less_trans l h)) more
      have two := two.copied fun y mem => copy_head (nodes y (by
        simp [cut.order, Shape.list, mem])) (by decide)
      have here := nodes x mem
      have code' := state2.2.1.chain .tipPlace
      have ⟨v2, v9, v18, v19, kept⟩ := regs2
      rv_run code' 60 84
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rw [two.none zero] at next
        have free : readLE heap2 (x + 24#64) 8 = 0#64 := by rv_fact
        refine reached ⟨state2, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩,
          _, ys, next, .inr ⟨by rv_fact, ?_, ?_⟩⟩
        · change _ = some (v 8)
          rw [v8]
          simp
        · change readLE heap2 (v 8 + 24#64) 8 = 0#64
          rwa [v8]
      · exact (right state2 two next ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_keeps⟩ child).1 (by rv_fact)
    have code' := code.chain .tipPlace
    constructor
    · intro u15
      rv_run code'
      rv_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
        code.uint with v heap2 step result
      obtain ⟨state2, nodes⟩ := place_next state stack step
      have code' := state2.2.1.chain .tipPlace
      by_cases less : R.Less k (key x)
      · replace result : v 10 = 1#64 := by simpa [less, flag] using result
        rv_run code' 56 80
        exact goLeft ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ state2 nodes
          (by rv_fact) (by rv_fact) less
      · replace result : v 10 = 0#64 := by simpa [less, flag] using result
        rv_run code' 56 80
        exact goRight ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ state2 nodes
          (by rv_fact) (by rv_fact) less
    · intro u8
      rv_run code'
      rv_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
        code.uint with v heap2 step result
      obtain ⟨state2, nodes⟩ := place_next state stack step
      have code' := state2.2.1.chain .tipPlace
      by_cases less : R.Less k (key x)
      · replace result : v 10 = 1#64 := by simpa [less, flag] using result
        rv_run code' 56 80
        exact goLeft ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ state2 nodes
          (by rv_fact) (by rv_fact) less
      · replace result : v 10 = 0#64 := by simpa [less, flag] using result
        rv_run code' 56 80
        exact goRight ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ state2 nodes
          (by rv_fact) (by rv_fact) less

/-- What the function returns: the node that has the entry, or a node with a free place. -/
def TipPlaced (R : Ranks) (t : Shape) (h : Word) (key : Word → Word) (k : Word)
    (q : Nat → Word) (heap : Memory) : Prop :=
  q 11 = 0#64 ∧ q 10 ∈ t.list ∧ key (q 10) = k ∨
    q 10 = 0#64 ∧ q 11 ≠ 0#64 ∧ ∃ b xs ys, TipSpot R t h key k (q 11) b xs ys heap

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem place_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 176#64, 176))
    (state : PlaceState p lib H cell h t key R k r m heap) (u2 : u 2 = r 2 - 80#64)
    (u19 : u 19 = cell) (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r)
    (result : ∀ q, q 10 = u 8 → q 11 = u 20 → TipPlaced R t h key k q heap) :
    Leads p lib ⟨coreRV64TipPlaceBase + 126#64, u, heap⟩
      (Returned ⟨coreRV64TipPlaceBase, r, m⟩ [(r 2 - 176#64, 176)] (TipPlaced R t h key k)) := by
  obtain ⟨host, code, changes, _, _, s1, s8, s9, s18, s19, s20, sg⟩ := state
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipPlace
  rv_run code'
  rv_run code'
  rv_return
  exact result _ (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The node `j` is the last one that does not come after the entry. The comparison with it tells
whether the set has the entry. -/
private theorem place_last (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 176#64, 176))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (state : PlaceState p lib H cell h t key R k r m heap)
    (cut : Cutting t (fun x => ¬R.Less k (key x)) (fun x => R.Less k (key x)) (xs ++ [j]) [] ys)
    {b : Word} (side : Side t h y b (xs ++ [j]) ys heap) (live : y ≠ 0#64)
    (regs : PlaceRegs cell r u) (u8 : u 8 = j) (u20 : u 20 = y) :
    Leads p lib ⟨coreRV64TipPlaceBase + 106#64, u, heap⟩
      (Returned ⟨coreRV64TipPlaceBase, r, m⟩ [(r 2 - 176#64, 176)] (TipPlaced R t h key k)) := by
  have ⟨host, code, changes, frozen, site, _⟩ := state
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u2, u9, u18, u19, kept⟩ := regs
  have order : t.list = (xs ++ [j]) ++ ys := by simpa using cut.order
  have mem : j ∈ t.list := by simp [order]
  have own := site.nodes.own j mem
  have name := site.nodes.holds j mem
  have shown := site.shown
  have value := site.value
  have far := site.far j mem
  have away := site.away
  have code' := code.chain .tipPlace
  rv_run code'
  rv_call (leads_rankCompare (one := site.ranks j mem) (two := site.rank)) host code.header
    code.uint with v heap2 step result
  obtain ⟨state2, nodes⟩ := place_next state stack step
  have code' := state2.2.1.chain .tipPlace
  by_cases less : R.Less (key j) k
  · replace result : v 10 = 1#64 := by simpa [less, flag] using result
    rv_run code' 126
    rv_run code' 126
    refine place_exit link stack state2 (by rv_fact) (by rv_fact) (by rv_keeps)
      fun q q10 q11 => .inr ⟨by rv_fact, ?_, b, xs ++ [j], ys, order, fun x inside => ?_,
        cut.high, ?_⟩
    · rwa [show q 11 = y by rv_fact]
    · rcases List.mem_append.mp inside with inside | inside
      · rw [order] at sorted
        exact R.less_trans ((List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 x
          inside j (.head _)) less
      · rwa [List.mem_singleton.mp inside]
    · rw [show q 11 = y by rv_fact]
      exact side_copied side order nodes
  · replace result : v 10 = 0#64 := by simpa [less, flag] using result
    rv_run code' 126
    rv_run code' 126
    refine place_exit link stack state2 (by rv_fact) (by rv_fact) (by rv_keeps)
      fun q q10 q11 => .inl ⟨by rv_fact, ?_⟩
    rw [show q 10 = j by rv_fact]
    exact ⟨mem, R.less_same less (cut.low j (by simp))⟩

set_option maxRecDepth 65536 in
/-- `_M_get_insert_unique_pos` searches the entry with its address at A1 in the set at A0. A1 is
zero if the set has the entry. Otherwise A1 is the place for the new node. -/
theorem leads_tipPlace {sp : Word} (host : Host p lib cell m) (code : ChainCode p m)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 176#64, 176))
    (site : TipSearch p H (sp - 176#64, 176) h t key R k a m)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y)) (r2 : r 2 = sp)
    (r10 : r 10 + 8#64 = h) (r11 : r 11 = a) :
    Leads p lib ⟨coreRV64TipPlaceBase, r, m⟩
      (Returned ⟨coreRV64TipPlaceBase, r, m⟩ [(r 2 - 176#64, 176)]
        (TipPlaced R t h key k)) := by
  subst r2 r10 r11
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipPlace
  have object := site.nodes.object
  have off := site.gap (r 10 + 8#64, 40) (.head _)
  rv_run code'
  refine leads_pause (known := fun heap => Changes [(r 2 - 80#64, 80)] m heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = readLE m cell 8 ∧ Host p lib cell heap ∧ ChainCode p heap)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, host, code⟩ ?_
  rintro heap ⟨step, s1, s8, s9, s18, s19, s20, sg, host, code⟩
  have frame : Part (r 2 - 80#64, 80) (r 2 - 176#64, 176) := by region
  have same : Frozen p m heap := changes_frozen step (by simpa using by region)
  have guardCopy : Copy m heap cell cell 8 := fixed_copy same guardFixed
  have wide : Changes [(r 2 - 176#64, 176)] m heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩)
  have now := site.changed wide
  have state : PlaceState p lib H cell (r 10 + 8#64) t key R k r m heap := ⟨host, code, wide,
    same, now, s1, s8, s9, s18, s19, s20, by rv_fact⟩
  have tree := now.nodes.tree.tree
  have root : readLE heap (r 10 + 16#64) 8 = readLE m (r 10 + 16#64) 8 := by rv_fact
  have front : readLE heap (r 10 + 24#64) 8 = readLE m (r 10 + 24#64) 8 := by rv_fact
  have head : readLE m (r 10 + 24#64) 8 = t.list.headD (r 10 + 8#64) := by
    have := site.nodes.tree.first
    rwa [BitVec.add_assoc] at this
  have code' := state.2.1.chain .tipPlace
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  have live : r 10 + 8#64 ≠ 0#64 := host.live (by region)
  refine leads_branch (fun none => ?_) fun more => ?_
  · have empty := tree.none none
    rw [empty, List.headD_nil] at head
    have leaf : t = .leaf := by
      cases t with
      | leaf => rfl
      | node => simp [Shape.list] at empty
    rv_run code' 126
    rv_run code' 126
    refine place_exit link stack state (by rv_fact) (by rv_fact) (by rv_keeps)
      fun q q10 q11 => .inr ⟨by rv_fact, ?_, 1#64, [], [], empty, by simp, by simp,
        .inl ⟨rfl, .inl ⟨leaf, by rv_fact⟩⟩⟩
    rwa [show q 11 = r 10 + 8#64 by rv_fact]
  · refine ((place_walk (xs := []) (ys := []) stack sorted state tree ⟨by simp, by simp, by simp⟩
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ more).2 (by rv_fact)).bind ?_
    rintro ⟨_, v, fin⟩ ⟨rfl, state, ⟨v2, v9, v18, v19, kept⟩, xs, ys, cut, place⟩
    dsimp only at state v2 v9 v18 v19 place ⊢
    replace kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] v r := kept
    obtain ⟨x, v8⟩ : ∃ x, v 8 = x := ⟨_, rfl⟩
    rw [v8] at place
    have ⟨host, code, changes, frozen, site, _⟩ := state
    have order : t.list = xs ++ ys := by simpa using cut.order
    have code' := code.chain .tipPlace
    rcases place with ⟨v10, first, free⟩ | ⟨v10, last, free⟩
    · obtain ⟨ws, rfl⟩ : ∃ ws, ys = x :: ws := by
        cases ys with
        | nil => simp at first
        | cons z ws => exact ⟨ws, by simpa using first⟩
      have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
      have real := site.nodes.tree.tree.nonzero x (by simp [order])
      have object := site.nodes.object
      have nodup := site.nodes.nodup
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, j, rfl⟩
      · rw [order, List.nil_append, List.headD_cons] at head
        rv_run code' 86 106
        rv_run code' 126
        rv_run code' 126
        refine place_exit link stack state (by rv_fact) (by rv_fact) (by rv_keeps)
          fun q q10 q11 => .inr ⟨by rv_fact, ?_, 1#64, [], _, order, by simp, cut.high, ?_⟩
        · rwa [show q 11 = x by rv_fact]
        · rw [show q 11 = x by rv_fact]
          exact .inl ⟨rfl, .inr ⟨rfl, free⟩⟩
      · rw [List.concat_eq_append] at cut order
        have differs : t.list.headD (r 10 + 8#64) ≠ x := fun same => by
          have twice := (List.nodup_cons.mp nodup).2
          rw [order] at same twice
          cases zs with
          | nil =>
            obtain rfl : j = x := same
            simp at twice
          | cons z zs =>
            obtain rfl : z = x := same
            simp at twice
        rv_run code' 86 106
        rv_run code' 126 158
        refine leads_branch (fun same => absurd same differs) fun _ => ?_
        rv_run code'
        rv_call (leads_treeBack (c := false) (t := t) (h := r 10 + 8#64) (xs := zs) (x := j)
          (y := x) (ys := ws ++ [r 10 + 8#64]) code.tree (tree := site.nodes.tree)
          (nodup := nodup) (shown := site.nodes.shown) (split := by simp [order]))
          with q out changes1 q10
        obtain rfl : fin = out := .symm <| funext fun a => changes1 a fun _ mem => nomatch mem
        have code' := code.chain .tipPlace
        rv_run code' 106
        exact place_last (b := 1#64) link stack sorted state cut (.inl ⟨rfl, .inr ⟨rfl, free⟩⟩)
          real ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
          (by rv_fact)
    · obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp last
      rv_run code' 106
      rv_run code' 106
      exact place_last link stack sorted state cut (.inr ⟨rfl, last, free⟩)
        (site.nodes.tree.tree.nonzero x (by simp [order]))
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain
