import BtcLean.Impl.ISA.RV64.Chain.Tips.TipPlace
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.X86.Chain.Tips.RankCompare
import BtcLean.Impl.ISA.X86.Chain.TreeBack

/-!
  # The place of a new candidate tip in Core on x86-64

  Checked claims:
  * `leads_tipPlace`: `_M_get_insert_unique_pos` tells whether the set of candidate tips has the
    entry. If not, it returns a node with a free place for the new one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Cutting Planted Ranks Shape Side TipSearch TipSpot changes_copy
  changes_frozen copy_head copy_trans fixed_copy flag node_part setParts side_copied)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok}
  {h fs k x y q a j : Word} {t s : Shape} {key : Word → Word} {R : Ranks}
  {m heap mid : Memory} {r u w : Nat → Word} {f g : Flags} {xs ys : List Word}
  {b : Word × Nat}

/-- The memory during the search. -/
private def PlaceState (p : Permissions) {ok : Word → Prop} (H : Heap ok) (fs h : Word)
    (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word) (m heap : Memory) :
    Prop :=
  ChainCode p heap ∧ Changes [(r 4 - 152#64, 152)] m heap ∧ Frozen (user p) m heap ∧
    TipSearch (user p) H (r 4 - 152#64, 152) h t key R k (r 6) heap ∧
      readLE heap (r 4) 8 = readLE m (r 4) 8 ∧ readLE heap (r 4 - 8#64) 8 = r 13 ∧
      readLE heap (r 4 - 16#64) 8 = r 12 ∧ readLE heap (r 4 - 24#64) 8 = r 5 ∧
      readLE heap (r 4 - 32#64) 8 = r 3 ∧
      readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

/-- The registers during the search. -/
private def PlaceRegs (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 56#64 ∧ u 5 = r 7 ∧ u 12 = r 6 ∧ Forward u ∧ Keeps [14, 15] u r

/-- The memory after a comparison. -/
private theorem place_next (host : Host p lib fs) (state : PlaceState p H fs h t key R k r m mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152))
    (step : Changes [b] mid heap) (inner : Part b (r 4 - 152#64, 96)) :
    PlaceState p H fs h t key R k r m heap ∧ ∀ y ∈ t.list, Copy mid heap y y 40 := by
  obtain ⟨code, changes, frozen, site, back, s13, s12, s5, s3, sg⟩ := state
  replace step : Changes [(r 4 - 152#64, 96)] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inner⟩)
  have part : Part (r 4 - 152#64, 96) (r 4 - 152#64, 152) := .head (by decide)
  have same : Frozen (user p) mid heap :=
    changes_frozen (p := user p) step (by simpa using by region)
  have wide : Changes [(r 4 - 152#64, 152)] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  have guard := fixed_copy (p := user p) same host.guardFixed
  refine ⟨⟨code.frozen same, changes.trans wide, frozen.trans same, site.changed wide,
    by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩,
    fun y mem => changes_copy step ?_⟩
  simpa using (site.gap _ (node_part mem)).mono part

/-- The end of the walk. RBX is a node with a free place, AL tells whether the place is the left
one. -/
private def PlaceFound (p : Permissions) {ok : Word → Prop} (H : Heap ok) (fs h : Word)
    (t : Shape) (key : Word → Word) (R : Ranks) (k : Word) (r : Nat → Word) (m : Memory)
    (v : Nat → Word) (fin : Memory) : Prop :=
  PlaceState p H fs h t key R k r m fin ∧ PlaceRegs r v ∧
    ∃ xs ys, Cutting t (fun x => ¬R.Less k (key x)) (fun x => R.Less k (key x)) xs [] ys ∧
      ((v 0).setWidth 8 = 1#8 ∧ ys.head? = some (v 3) ∧ readLE fin (v 3 + 16#64) 8 = 0#64 ∨
        (v 0).setWidth 8 = 0#8 ∧ xs.getLast? = some (v 3) ∧ readLE fin (v 3 + 24#64) 8 = 0#64)

set_option maxRecDepth 65536 in
/-- The walk from a node. Its address is in RBX. -/
private theorem place_walk (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (state : PlaceState p H fs h t key R k r m heap) (tree : Planted heap s x q)
    (cut : Cutting t (fun x => ¬R.Less k (key x)) (fun x => R.Less k (key x)) xs s.list ys)
    (regs : PlaceRegs r u) (real : x ≠ 0#64) (u3 : u 3 = x) :
    Leads p lib ⟨coreAMD64TipPlaceBase + 59#64, u, g, heap, fs⟩
      (Reached (coreAMD64TipPlaceBase + 91#64) fs (PlaceFound p H fs h t key R k r m)) := by
  induction s generalizing heap u g x q xs ys with
  | leaf => exact absurd tree real
  | node red l y s' left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have ⟨code, _, _, site, _⟩ := state
    have ⟨guard, guardFixed, keep, bytes, null⟩ := host
    have ⟨u4, u5, u12, df, kept⟩ := regs
    have mem : x ∈ t.list := by simp [cut.order, Shape.list]
    have own : Owned (reads p) (writes p) 8 (x, 40) := site.nodes.own x mem
    have name := site.nodes.holds x mem
    have shown : Shown (reads p) 8 (r 6, 8) := site.shown
    have value := site.value
    have far := site.far x mem
    have away := site.away
    have code' := code.chain .tipPlace
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] heap e ∧
      readLE e (r 4 - 64#64) 8 = 4377739#64) ⟨by region, by x_fact⟩ ?_
    clear code code' value
    rintro e ⟨push, ret⟩
    obtain ⟨state1, nodes1⟩ := place_next host state stack push (by region)
    have ⟨code, _, _, site, _⟩ := state1
    x_call (leads_rankCompare (one := site.rank) (two := site.ranks x mem)) host code.header
      code.uint with v heap2 step result
    obtain ⟨state2, nodes2⟩ := place_next host state1 stack step (by region)
    have nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40 := fun y mem =>
      copy_trans (nodes2 y mem) (nodes1 y mem)
    have here := nodes x mem
    clear nodes1 nodes2 push step ret code site
    have code' := state2.1.chain .tipPlace
    by_cases less : R.Less k (key x)
    · replace result : (v 0).setWidth 8 = 1#8 := by simpa [less, flag] using result
      have next := cut.left sorted (fun h k => R.less_trans k h) less
      have one := one.copied fun y mem => copy_head (nodes y (by
        simp [cut.order, Shape.list, mem])) (by decide)
      x_run code' 56 59 91
      rw [result]
      simp only [ite_eq_right (by decide : ¬1#8 = 0#8)]
      have free : readLE heap2 (x + 16#64) 8 = readLE heap (x + 16#64) 8 := by x_fact
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rw [one.none zero] at next
        exact reached ⟨state2, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩,
          xs, _, next, .inl ⟨result, by simp only [↓readPut]; rfl,
            by simp only [↓readPut, free]; exact zero⟩⟩
      · x_run code' 59
        exact left state2 one next ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩ child
          (by x_fact)
    · replace result : (v 0).setWidth 8 = 0#8 := by simpa [less, flag] using result
      have next := cut.right sorted (fun h k l => k (R.less_trans l h)) less
      have two := two.copied fun y mem => copy_head (nodes y (by
        simp [cut.order, Shape.list, mem])) (by decide)
      x_run code' 56 59 91
      rw [result]
      simp only
      have free : readLE heap2 (x + 24#64) 8 = readLE heap (x + 24#64) 8 := by x_fact
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rw [two.none zero] at next
        exact reached ⟨state2, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩,
          _, ys, next, .inr ⟨result, by simp only [↓readPut]; simp,
            by simp only [↓readPut, free]; exact zero⟩⟩
      · x_run code' 59
        exact right state2 two next ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩
          child (by x_fact)

/-- What the function returns: the node that has the entry, or a node with a free place. -/
def TipPlaced (R : Ranks) (t : Shape) (h : Word) (key : Word → Word) (k : Word)
    (q : Nat → Word) (heap : Memory) : Prop :=
  q 2 = 0#64 ∧ q 0 ∈ t.list ∧ key (q 0) = k ∨
    q 0 = 0#64 ∧ q 2 ≠ 0#64 ∧ ∃ b xs ys, TipSpot R t h key k (q 2) b xs ys heap

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem place_exit (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152)) (top : Shown (reads p) 8 (r 4, 8))
    (state : PlaceState p H fs h t key R k r m heap) (u4 : u 4 = r 4 - 56#64) (df : Forward u)
    (kept : Keeps [14, 15] u r)
    (result : ∀ q, q 0 = u 3 → q 2 = u 13 → TipPlaced R t h key k q heap) :
    Leads p lib ⟨coreAMD64TipPlaceBase + 145#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64TipPlaceBase, r, f, m, fs⟩ [(r 4 - 152#64, 152)]
        (TipPlaced R t h key k)) := by
  obtain ⟨code, changes, _, _, back, s13, s12, s5, s3, sg⟩ := state
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipPlace
  x_run code'
  x_run code'
  x_return
  exact result _ (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The node `j` is the last one that does not come after the entry. The comparison with it tells
whether the set has the entry. -/
private theorem place_last (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152)) (top : Shown (reads p) 8 (r 4, 8))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (state : PlaceState p H fs h t key R k r m heap)
    (cut : Cutting t (fun x => ¬R.Less k (key x)) (fun x => R.Less k (key x)) (xs ++ [j]) [] ys)
    {b : Word} (side : Side t h y b (xs ++ [j]) ys heap) (live : y ≠ 0#64)
    (regs : PlaceRegs r u) (u3 : u 3 = j) (u13 : u 13 = y) :
    Leads p lib ⟨coreAMD64TipPlaceBase + 115#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64TipPlaceBase, r, f, m, fs⟩ [(r 4 - 152#64, 152)]
        (TipPlaced R t h key k)) := by
  have ⟨code, _, _, site, _⟩ := state
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u5, u12, df, kept⟩ := regs
  have order : t.list = (xs ++ [j]) ++ ys := by simpa using cut.order
  have mem : j ∈ t.list := by simp [order]
  have own : Owned (reads p) (writes p) 8 (j, 40) := site.nodes.own j mem
  have name := site.nodes.holds j mem
  have shown : Shown (reads p) 8 (r 6, 8) := site.shown
  have value := site.value
  have far := site.far j mem
  have away := site.away
  have code' := code.chain .tipPlace
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] heap e ∧
    readLE e (r 4 - 64#64) 8 = 4377795#64) ⟨by region, by x_fact⟩ ?_
  clear code code' value
  rintro e ⟨push, ret⟩
  obtain ⟨state1, nodes1⟩ := place_next host state stack push (by region)
  have ⟨code, _, _, site, _⟩ := state1
  x_call (leads_rankCompare (one := site.ranks j mem) (two := site.rank)) host code.header
    code.uint with v heap2 step result
  obtain ⟨state2, nodes2⟩ := place_next host state1 stack step (by region)
  have nodes : ∀ y ∈ t.list, Copy heap heap2 y y 40 := fun y mem =>
    copy_trans (nodes2 y mem) (nodes1 y mem)
  clear nodes1 nodes2 push step ret code site
  have code' := state2.1.chain .tipPlace
  by_cases less : R.Less (key j) k
  · replace result : (v 0).setWidth 8 = 1#8 := by simpa [less, flag] using result
    x_run code' 145
    refine place_exit host link stack top state2 (by x_fact) (by x_fact) (by x_keeps)
      fun q q0 q2 => ?_
    replace q0 : q 0 = 0#64 := by rw [q0]; simp [↓readPut, result]
    replace q2 : q 2 = y := by rw [q2]; simp [↓readPut, result]
    refine .inr ⟨q0, q2 ▸ live, b, xs ++ [j], ys, order, fun x inside => ?_, cut.high,
      q2 ▸ side_copied side order nodes⟩
    rcases List.mem_append.mp inside with inside | inside
    · rw [order] at sorted
      exact R.less_trans ((List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 x
        inside j (.head _)) less
    · rwa [List.mem_singleton.mp inside]
  · replace result : (v 0).setWidth 8 = 0#8 := by simpa [less, flag] using result
    x_run code' 145
    refine place_exit host link stack top state2 (by x_fact) (by x_fact) (by x_keeps)
      fun q q0 q2 => ?_
    replace q0 : q 0 = j := by rw [q0]; simp [↓readPut, result]
    replace q2 : q 2 = 0#64 := by rw [q2]; simp [↓readPut, result]
    exact .inl ⟨q2, q0 ▸ mem, q0 ▸ R.less_same less (cut.low j (by simp))⟩

set_option maxRecDepth 65536 in
/-- `_M_get_insert_unique_pos` searches the entry with its address at RSI in the set at RDI. RDX
is zero if the set has the entry. Otherwise RDX is the place for the new node. -/
theorem leads_tipPlace {sp : Word} (host : Host p lib fs) (code : ChainCode p m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152)) (top : Shown (reads p) 8 (r 4, 8))
    (site : TipSearch (user p) H (sp - 152#64, 152) h t key R k a m)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y)) (r4 : r 4 = sp)
    (r7 : r 7 + 8#64 = h) (r6 : r 6 = a) :
    Leads p lib ⟨coreAMD64TipPlaceBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64TipPlaceBase, r, f, m, fs⟩ [(r 4 - 152#64, 152)]
        (TipPlaced R t h key k)) := by
  subst r4 r7 r6
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipPlace
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := site.nodes.object
  have off := site.gap (r 7 + 8#64, 40) (.head _)
  x_run code' 59 200
  refine leads_pause (known := fun heap => Changes [(r 4 - 56#64, 56)] m heap ∧
    readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 13 ∧ readLE heap (r 4 - 16#64) 8 = r 12 ∧
    readLE heap (r 4 - 24#64) 8 = r 5 ∧ readLE heap (r 4 - 32#64) 8 = r 3 ∧
    readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8 ∧ ChainCode p heap)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, code⟩ ?_
  clear code code'
  rintro heap ⟨step, back, s13, s12, s5, s3, sg, code⟩
  have frame : Part (r 4 - 56#64, 56) (r 4 - 152#64, 152) := by region
  have same : Frozen (user p) m heap :=
    changes_frozen (p := user p) step (by simpa using by region)
  have fixed := fixed_copy (p := user p) same guardFixed
  have wide : Changes [(r 4 - 152#64, 152)] m heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩)
  have now := site.changed wide
  have state : PlaceState p H fs (r 7 + 8#64) t key R k r m heap := ⟨code, wide, same, now, back,
    s13, s12, s5, s3, by x_fact⟩
  have tree := now.nodes.tree.tree
  have root : readLE heap (r 7 + 16#64) 8 = readLE m (r 7 + 16#64) 8 := by x_fact
  have head : readLE m (r 7 + 24#64) 8 = t.list.headD (r 7 + 8#64) := by
    have := site.nodes.tree.first
    rwa [BitVec.add_assoc] at this
  have code' := state.1.chain .tipPlace
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  have live : r 7 + 8#64 ≠ 0#64 := host.live (by region)
  refine leads_branch (fun none => ?_) fun more => ?_
  · have empty := tree.none none
    rw [empty, List.headD_nil] at head
    have leaf : t = .leaf := by
      cases t with
      | leaf => rfl
      | node => simp [Shape.list] at empty
    x_run code' 95 145
    x_run code' 145
    x_run code' 145
    refine place_exit host link stack top state (by x_fact) (by x_fact) (by x_keeps)
      fun q q0 q2 => ?_
    replace q0 : q 0 = 0#64 := by x_fact
    replace q2 : q 2 = r 7 + 8#64 := by x_fact
    exact .inr ⟨q0, q2 ▸ live, 1#64, [], [], empty, by simp, by simp, .inl ⟨rfl, .inl ⟨leaf, q2⟩⟩⟩
  · refine from_there (place_walk (xs := []) (ys := []) host stack sorted state tree
      ⟨by simp, by simp, by simp⟩ ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩ more
        (by x_fact)) ?_
    rintro v g fin ⟨state, ⟨v4, v5, v12, df, kept⟩, xs, ys, cut, place⟩
    obtain ⟨x, v3⟩ : ∃ x, v 3 = x := ⟨_, rfl⟩
    rw [v3] at place
    have ⟨code, _, _, site, _⟩ := state
    have order : t.list = xs ++ ys := by simpa using cut.order
    have code' := code.chain .tipPlace
    rcases place with ⟨v0, first, free⟩ | ⟨v0, last, free⟩
    · obtain ⟨ws, rfl⟩ : ∃ ws, ys = x :: ws := by
        cases ys with
        | nil => simp at first
        | cons z ws => exact ⟨ws, by simpa using first⟩
      have real := site.nodes.tree.tree.nonzero x (by simp [order])
      have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := site.nodes.object
      have nodup := site.nodes.nodup
      x_run code' 115 192
      rw [v0, ite_eq_right (by decide : ¬1#8 = 0#8)]
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, j, rfl⟩
      · rw [order, List.nil_append, List.headD_cons] at head
        x_run code' 101 145
        x_run code' 145
        refine place_exit host link stack top state (by x_fact) (by x_fact) (by x_keeps)
          fun q q0 q2 => ?_
        replace q0 : q 0 = 0#64 := by x_fact
        replace q2 : q 2 = x := by x_fact
        exact .inr ⟨q0, q2 ▸ real, 1#64, [], _, order, by simp, cut.high,
          by rw [q2]; exact .inl ⟨rfl, .inr ⟨rfl, free⟩⟩⟩
      · rw [List.concat_eq_append] at cut order
        have differs : t.list.headD (r 7 + 8#64) ≠ x := fun same => by
          have twice := (List.nodup_cons.mp nodup).2
          rw [order] at same twice
          cases zs with
          | nil =>
            obtain rfl : j = x := same
            simp at twice
          | cons z zs =>
            obtain rfl : z = x := same
            simp at twice
        x_run code' 101 184
        refine leads_branch (fun same => absurd same differs) fun _ => ?_
        x_run code'
        refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] fin e ∧
          readLE e (r 4 - 64#64) 8 = 4377776#64) ⟨by region, by x_fact⟩ ?_
        clear code code'
        rintro e ⟨push, ret⟩
        obtain ⟨state1, nodes1⟩ := place_next host state stack push (by region)
        have ⟨code, _, _, site, _⟩ := state1
        x_call (leads_treeBack (c := false) (t := t) (h := r 7 + 8#64) (xs := zs) (x := j)
          (y := x) (ys := ws ++ [r 7 + 8#64]) code.tree (tree := site.nodes.tree)
          (nodup := nodup) (shown := site.nodes.shown) (split := by simp [order]))
          with q out changes1 q0
        obtain rfl : e = out := .symm <| funext fun a => changes1 a fun _ mem => nomatch mem
        have code' := code.chain .tipPlace
        x_run code' 115
        exact place_last (b := 1#64) host link stack top sorted state1 cut
          (side_copied (m := fin) (.inl ⟨rfl, .inr ⟨rfl, free⟩⟩) order nodes1) real
          ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩ (by x_fact) (by x_fact)
    · obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp last
      x_run code' 115 192
      rw [v0, ite_eq_left rfl]
      x_run code' 115
      exact place_last host link stack top sorted state cut (.inr ⟨rfl, last, free⟩)
        (site.nodes.tree.tree.nonzero x (by simp [order]))
        ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩ (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
