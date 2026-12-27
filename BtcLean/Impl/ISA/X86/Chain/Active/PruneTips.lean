import BtcLean.Impl.ISA.RV64.Chain.Active.PruneTips
import BtcLean.Impl.ISA.X86.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.X86.Chain.Tips.TipErase

/-!
  # The removal of worse candidates in Core on x86-64

  When the node has a new tip, `PruneBlockIndexCandidates` removes the candidates that come before
  the tip.

  Checked claims:
  * `leads_pruneTips`: the set keeps exactly the candidates that do not come before the tip.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Movable SelectionAt Shape Since changes_copy
  changes_frozen fixed_copy flag keeps_copy links node_part setParts set_small
  used_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {S b : Word × Nat}
  {fs k x : Word} {K : ChainPlace} {V : ChainView} {T : Shape} {r u : Nat → Word}
  {m mid heap : Memory} {f g : Flags} {ys : List Word}

/-- What the function may change, apart from the nodes that it returns. -/
abbrev pruneParts (K : ChainPlace) (V : ChainView) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4168#64, 4168) :: setParts (K.state + 160#64) V.tips.list

/-- The tree `T` has the last candidates. The program has returned the others, which come before
the entry `k`. -/
def Pruned (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (K : ChainPlace)
    (V : ChainView) (k : Word) (r : Nat → Word) (m : Memory) (T : Shape) (fin : Memory) : Prop :=
  SelectionAt (user p) H S K { V with tips := T } fin ∧ ∃ xs, V.tips.list = xs ++ T.list ∧
    (∀ x ∈ xs, K.tree.ranks.Less (V.key x) k) ∧
      Since H (xs.map (·, 40)) (pruneParts K V r) 0 m fin

/-- The code and the saved registers. -/
private def PruneSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  ChainCode p heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 14 ∧ readLE heap (r 4 - 16#64) 8 = r 13 ∧
    readLE heap (r 4 - 24#64) 8 = r 12 ∧ readLE heap (r 4 - 32#64) 8 = r 5 ∧
    readLE heap (r 4 - 40#64) 8 = r 3 ∧
    readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
private theorem PruneSaved.copied (saved : PruneSaved p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 48#64) (r 4 - 48#64) 56) :
    PruneSaved p fs r m heap := by
  obtain ⟨code, back, s14, s13, s12, s5, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩

/-- What the caller provides. -/
private def PruneSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (S : Word × Nat)
    (fs : Word) (K : ChainPlace) (V : ChainView) (k : Word) (r : Nat → Word) (m : Memory) : Prop :=
  Host p lib fs ∧ TipCover p lib H ∧ Canonical (readLE m (r 4) 8) ∧
    Owned (reads p) (writes p) 16 (r 4 - 4168#64, 4168) ∧ Shown (reads p) 8 (r 4, 8) ∧
      Part (r 4 - 4168#64, 4176) S ∧ V.active.getLast? = some k ∧ k ∈ K.known

/-- The part of the stack below the frame. -/
private abbrev under (r : Nat → Word) : Word × Nat := (r 4 - 4168#64, 4112)

/-- The memory between two calls. -/
private def PruneState (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (fs : Word)
    (K : ChainPlace) (V : ChainView) (k : Word) (r : Nat → Word) (m : Memory) (T : Shape)
    (heap : Memory) : Prop :=
  PruneSaved p fs r m heap ∧ Pruned p H S K V k r m T heap

/-- It survives a step that uses the stack below the frame. -/
private theorem PruneState.step (state : PruneState p H S fs K V k r m T mid)
    (site : PruneSite p lib H S fs K V k r m) (step : Changes [b] mid heap)
    (inner : Part b (under r)) : PruneState p H S fs K V k r m T heap := by
  obtain ⟨host, _, _, stack, _, part, _⟩ := site
  obtain ⟨saved, here, xs, split, less, trail⟩ := state
  have low : Part (under r) (r 4 - 4168#64, 4168) := .head (by decide)
  have wide : Part (under r) (r 4 - 4168#64, 4176) := .head (by decide)
  have quiet : Since H [] [b] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (here.used S (.head _))
      ((inner.trans wide).trans part)))
  have mine : RV64.Span (writes p) (r 4 - 4168#64) 4112 := by region
  replace step : Changes [under r] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inner⟩)
  exact ⟨saved.copied host (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr mine))
    (changes_copy step (List.forall_mem_singleton.mpr (by region))),
    here.quiet quiet (List.forall_mem_singleton.mpr ((inner.trans wide).trans part)),
    xs, split, less, trail.after quiet (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, inner.trans low⟩))⟩

/-- The registers between two rounds. -/
private def PruneRegs (K : ChainPlace) (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 56#64 ∧ u 5 = K.state ∧ u 13 = K.state + 160#64 ∧ Keeps [15] u r ∧ Forward u

/-- The end of the function. -/
private abbrev PruneEnd (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (fs : Word)
    (K : ChainPlace) (V : ChainView) (k : Word) (r : Nat → Word) (f : Flags) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64PruneTipsBase, r, f, m, fs⟩ (V.tips.list.map (·, 40) ++ pruneParts K V r)
    fun _ fin => ∃ T, Pruned p H S K V k r m T fin ∧ ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k

set_option maxRecDepth 65536 in
/-- The return of the function. The set is not empty. -/
private theorem prune_exit (site : PruneSite p lib H S fs K V k r m)
    (state : PruneState p H S fs K V k r m T heap) (regs : PruneRegs K r u) (some : x ∈ T.list)
    (rest : ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k) :
    Leads p lib ⟨coreAMD64PruneTipsBase + 160#64, u, g, heap, fs⟩
      (PruneEnd p H S fs K V k r f m) := by
  obtain ⟨host, _, link, stack, top, _⟩ := site
  obtain ⟨⟨code, back, s14, s13, s12, s5, s3, sg⟩, done⟩ := state
  obtain ⟨u4, u5, u13, kept, df⟩ := regs
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have object : Owned (reads p) (writes p) 8 (K.state + 160#64, 40) := done.1.tips.object
  have count : readLE heap (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length := done.1.count
  have code' := code.chain .pruneTips
  have more : BitVec.ofNat 64 T.list.length ≠ 0#64 := fun none => by
    have := congrArg BitVec.toNat none
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (set_small done.1.tips)] at this
    exact List.ne_nil_of_mem some (List.eq_nil_of_length_eq_zero this)
  x_run code'
  rw [ite_eq_right more]
  x_run code'
  have keeps : H.Keeps (V.tips.list.map (·, 40) ++ pruneParts K V r) m heap := by
    obtain ⟨_, xs, order, _, step⟩ := done
    refine step.keeps.parts fun q mem => ⟨q, ?_, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · refine List.mem_append_left _ (List.map_subset _ ?_ mem)
      rw [order]
      exact List.subset_append_left _ _
    · exact List.mem_append_right _ mem
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) keeps ⟨T, done, rest⟩

/-- What the loop needs at the start of a round. -/
private def PruneRound (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (fs : Word)
    (K : ChainPlace) (V : ChainView) (k : Word) (r : Nat → Word) (m : Memory) (T : Shape)
    (u : Nat → Word) (heap : Memory) : Prop :=
  PruneState p H S fs K V k r m T heap ∧ PruneRegs K r u ∧
    ∃ y ∈ T.list, ¬K.tree.ranks.Less (V.key y) k

set_option maxRecDepth 65536 in
/-- One round of the loop. The first candidate of the set is in the node `x`. -/
private theorem prune_round (site : PruneSite p lib H S fs K V k r m)
    (round : PruneRound p H S fs K V k r m T u heap) (u12 : u 12 = x) (order : T.list = x :: ys)
    (next : ∀ {y zs T u g heap}, ys = y :: zs → T.list = y :: zs → u 12 = y →
      PruneRound p H S fs K V k r m T u heap →
        Leads p lib ⟨coreAMD64PruneTipsBase + 146#64, u, g, heap, fs⟩
          (PruneEnd p H S fs K V k r f m)) :
    Leads p lib ⟨coreAMD64PruneTipsBase + 146#64, u, g, heap, fs⟩
      (PruneEnd p H S fs K V k r f m) := by
  obtain ⟨state, regs, rest⟩ := round
  have ⟨host, cover, link, stack, top, part, last, known⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have mem : x ∈ T.list := by simp [order]
  have ⟨⟨code, _⟩, here, _⟩ := state
  have ⟨u4, u5, u13, kept, df⟩ := regs
  have node : Owned (reads p) (writes p) 8 (x, 40) := here.tips.own x mem
  have holds := here.tips.holds x mem
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
  have first := here.first
  obtain ⟨e, ending, some, shownTip, tipHere, tipGap⟩ := here.tip last
  have shownTip : Shown (reads p) 8 _ := shownTip
  have code' := code.chain .pruneTips
  x_run code' 64
  rw [ite_eq_right some]
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] heap e ∧
    readLE e (r 4 - 64#64) 8 = 4125265#64) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e1 ⟨push, ret⟩
  replace state := state.step site push (by region)
  clear push first holds ending tipHere fields node
  have ⟨⟨code, _⟩, here, _⟩ := state
  have entry := here.entries _ (here.known x mem)
  have tip := here.entries k known
  have low : Part (r 4 - 152#64, 88) (r 4 - 4168#64, 4176) := by region
  have slice (a : Word) : Part (a + 40#64, 104) (a, 152) :=
    .at_ (s := (a, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
  have clear (a : Word) (mem : a ∈ K.known) : Apart (r 4 - 152#64, 88) (a + 40#64, 104) :=
    ((here.below.2.2.2.2.2 a mem).mono (low.trans part)).mono_right (slice a)
  have clearX := clear _ (here.known x mem)
  have clearK := clear k known
  x_call (leads_rankCompare (a := V.key x) (b := k) (R := K.tree.ranks) host code.header code.uint
    (one := entry.rank) (two := tip.rank)) with v e2 step1 v0
  replace state := state.step site step1 (by region)
  clear step1 ret clearX clearK entry tip shownTip
  have ⟨⟨code, _⟩, here, xs, split, less, _⟩ := state
  have code' := code.chain .pruneTips
  by_cases worse : K.tree.ranks.Less (V.key x) k
  swap
  · replace v0 : (v 0).setWidth 8 = 0#8 := by simpa [worse, flag] using v0
    x_run code' 160
    rw [v0, ite_eq_left rfl]
    refine prune_exit site state ⟨by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact⟩ mem
      fun y inside => ?_
    rw [order] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact worse
    · have sorted : T.list.Pairwise fun x y => K.tree.ranks.Less (V.key x) (V.key y) := here.sorted
      rw [order] at sorted
      exact fun under => worse
        (K.tree.ranks.less_trans ((List.pairwise_cons.mp sorted).1 y inside) under)
  replace v0 : (v 0).setWidth 8 = 1#8 := by simpa [worse, flag] using v0
  x_run code'
  rw [v0, ite_eq_right (by decide)]
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] e2 e ∧
    readLE e (r 4 - 64#64) 8 = 4125277#64) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e3 ⟨push, ret⟩
  replace state := state.step site push (by region)
  clear push here split less
  have ⟨⟨code, _⟩, here, _⟩ := state
  have nodes := here.tips
  have own : Owned (reads p) (writes p) 8 (K.state + 160#64, 40) := nodes.object
  have live : K.state + 160#64 ≠ 0#64 := host.live (by region)
  x_call (leads_treeNext (t := T) (h := K.state + 160#64) (xs := []) (x := x) (ys := ys)
    code.index (tree := nodes.tree) (nodup := nodes.nodup) (shown := nodes.shown) (live := live)
    (split := order)) with w e4 changes w0
  obtain rfl : e3 = e4 := .symm <| funext fun a => changes a fun _ mem => nomatch mem
  have code' := code.chain .pruneTips
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] e3 e ∧
    readLE e (r 4 - 64#64) 8 = 4125291#64) ⟨by region, by x_fact⟩ ?_
  clear code code' changes ret nodes here
  rintro e4 ⟨push, ret⟩
  replace state := state.step site push (by region)
  clear push
  have ⟨saved, here, xs, split, less, trail⟩ := state
  have ⟨code, _⟩ := saved
  have nodes := here.tips
  have inner : Part (under r) (r 4 - 4168#64, 4176) := .head (by decide)
  have gap : ∀ q ∈ setParts (K.state + 160#64) T.list, Apart (r 4 - 4168#64, 4176) q := fun q mem =>
    (here.below.2.2.2.1 q mem).mono part
  have away (q : Word × Nat) (mem : q ∈ setParts (K.state + 160#64) T.list) : Apart (under r) q :=
    (gap q mem).mono inner
  have taken : H.Owned e4 (r 4 - 4168#64) 4176 := used_part (here.used S (.head _)) part
  have used : H.Owned e4 (r 4 - 4168#64) 4112 := used_part taken inner
  have low : Part (r 4 + 18446744073709551552#64 - 4096#64, 4104) (under r) := by region
  have movable : Movable (user p) (r 4 + 18446744073709551552#64 - 4096#64, 4104)
      ((K.state + 160#64) :: T.list) := nodes.movable fun q mem => (away q mem).mono low
  x_call (leads_treeUnlink (t := T) (h := K.state + 160#64) (xs := []) (x := x) (ys := ys)
    cover.unlink (tree := nodes.tree) (order := order)) with c e5 linked result
  obtain ⟨c0, T', tree, order'⟩ := result
  replace linked : Changes (under r :: ((K.state + 160#64) :: T.list).map links) e4 e5 :=
    linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)
  have code' := code.chain .pruneTips
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] e5 e ∧
    readLE e (r 4 - 64#64) 8 = 4125304#64 ∧ ChainCode p e) ⟨by region, by x_fact, code⟩ ?_
  clear code code' ret
  rintro e6 ⟨push, ret, code⟩
  have still (b : Word) (mem : b ∈ (K.state + 160#64) :: T.list) : Copy e5 e6 b b 32 := by
    refine changes_copy push (List.forall_mem_singleton.mpr
      (((away (b, 40) ?_).mono (by region)).mono_right (.head (by decide))))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact node_part mem
  replace tree := tree.copied (still _ (.head _)) fun y mem => still y (.tail _ (by
    rw [order'] at mem
    exact order ▸ (List.sublist_cons_self x ys).mem mem))
  replace linked := linked.trans (push.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, by region⟩))
  obtain ⟨_, second, block, _⟩ := nodes.unlinked linked tree order order' used away
  x_heap (leads_delete (H := H) (n := 40) cover.heaps) with q e7 after others3 gone
  replace gone : H.Release [under r] e6 e7 x 40 :=
    release_wider gone (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  obtain ⟨nodes7, step7, same⟩ := nodes.freed linked tree order order' used away gone
  have frame : Part (r 4 - 48#64, 56) (r 4 - 4168#64, 4176) := by region
  have far := fun q inside => (gap q inside).symm.mono_right frame
  have mine : RV64.Span (writes p) (r 4 - 4168#64) 4112 := by region
  replace saved : PruneSaved p fs r m e7 := by
    refine (saved.copied host (changes_frozen (p := user p) linked ?_)
      (changes_copy linked ?_)).copied host after (keeps_copy others3
        (second.owned (used_part taken frame)) (List.forall_mem_cons.mpr
          ⟨far _ (node_part mem), List.forall_mem_singleton.mpr (by region)⟩))
    · refine List.forall_mem_cons.mpr ⟨mine, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact (movable.own y one).write
    · refine List.forall_mem_cons.mpr ⟨by region, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact (far (y, 40) (List.mem_map_of_mem (f := fun x => (x, 40)) one)).mono
        (.head (by decide))
  have place : K.state + 160#64 + 32#64 = K.state + 192#64 := by rw [BitVec.add_assoc]; rfl
  have count7 : readLE e7 (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length := by
    have old : readLE e4 (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length := here.count
    rw [place] at same
    x_fact
  have fewer : BitVec.ofNat 64 T.list.length + 18446744073709551615#64 =
      BitVec.ofNat 64 T'.list.length := by
    rw [order, order', List.length_cons, BitVec.ofNat_add _ 1, BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨y, zs, rfl⟩ : ∃ y zs, ys = y :: zs := by
    obtain ⟨y, inside, better⟩ := rest
    rw [order] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact absurd worse better
    · exact List.exists_cons_of_ne_nil (List.ne_nil_of_mem inside)
  replace order' : T'.list = y :: zs := order'
  have ahead : y ≠ K.state + 160#64 := fun same =>
    (List.nodup_cons.mp nodes.nodup).1 (by simp [order, ← same])
  have ⟨code, _⟩ := saved
  have code' := code.chain .pruneTips
  x_run code'
  rw [List.headD_cons, ite_eq_right ahead, show readLE e4 (K.state + 192#64) 8 =
    BitVec.ofNat 64 T.list.length from here.count, fewer]
  refine leads_pause (known := fun fin => Changes [(K.state + 192#64, 8)] e7 fin ∧
    readLE fin (K.state + 192#64) 8 = BitVec.ofNat 64 T'.list.length) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro fin ⟨stores, count8⟩
  obtain ⟨nodes8, step8⟩ := nodes7.counted (by rwa [place])
  have step := (step7.after step8 (List.forall_mem_singleton.mpr
    (.inl ⟨_, .tail _ (.head _), .refl⟩))).parts (List.forall_mem_cons.mpr
      ⟨⟨(r 4 - 4168#64, 4168), .head _, .head (by decide)⟩, fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)
  have slice : Part (K.state + 192#64, 8) (K.state + 160#64, 40) := by region
  have mine : RV64.Span (writes p) (K.state + 192#64) 8 := by region
  replace saved : PruneSaved p fs r m fin := saved.copied host
    (changes_frozen (p := user p) stores (List.forall_mem_singleton.mpr mine))
    (changes_copy stores (List.forall_mem_singleton.mpr ((far _ (.head _)).mono slice)))
  have code' := saved.1.chain .pruneTips
  x_run code' 146
  have least : Part (r 4 - 4168#64, 4168) (r 4 - 4168#64, 4176) := .head (by decide)
  refine next rfl order' (by x_fact; rfl) ⟨⟨saved, here.fewer (least.trans part)
    (List.forall_mem_singleton.mpr ⟨x, mem, rfl⟩) ?_ nodes8 (by rwa [place]) step, xs ++ [x], ?_,
      ?_, ?_⟩, ⟨by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact⟩, ?_⟩
  · rw [order', order]
    exact List.sublist_cons_self _ _
  · rw [split, order, order', List.append_assoc]
    rfl
  · exact List.forall_mem_append.mpr ⟨less, List.forall_mem_singleton.mpr worse⟩
  · rw [List.map_append]
    refine trail.both (step.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, fun q inside =>
      ⟨q, .tail _ ?_, .refl⟩⟩))
    have sub : T.list.Sublist V.tips.list := by
      rw [split]
      exact List.sublist_append_right _ _
    exact ((sub.map fun x => (x, 40)).cons_cons (K.state + 160#64, 40)).mem inside
  · obtain ⟨z, inside, better⟩ := rest
    rw [order] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact absurd worse better
    · exact ⟨z, order' ▸ inside, better⟩

/-- The loop. -/
private theorem prune_loop (site : PruneSite p lib H S fs K V k r m)
    (round : PruneRound p H S fs K V k r m T u heap) (u12 : u 12 = x) (order : T.list = x :: ys) :
    Leads p lib ⟨coreAMD64PruneTipsBase + 146#64, u, g, heap, fs⟩
      (PruneEnd p H S fs K V k r f m) := by
  induction ys generalizing x T u g heap with
  | nil => exact prune_round site round u12 order fun eq => nomatch eq
  | cons y zs loop =>
    refine prune_round site round u12 order fun eq order' u12' more => ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact loop more u12' order'

set_option maxRecDepth 65536 in
/-- `PruneBlockIndexCandidates` removes the candidates of the `Chainstate` at RDI that come before
the tip `k`. One candidate does not come before it. -/
theorem leads_pruneTips (host : Host p lib fs) (code : ChainCode p m) (cover : TipCover p lib H)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4168#64, 4168)) (top : Shown (reads p) 8 (r 4, 8))
    (part : Part (r 4 - 4168#64, 4176) S) (r7 : r 7 = K.state)
    (here : SelectionAt (user p) H S K V m) (last : V.active.getLast? = some k)
    (known : k ∈ K.known) (rest : ∃ x ∈ V.tips.list, ¬K.tree.ranks.Less (V.key x) k) :
    Leads p lib ⟨coreAMD64PruneTipsBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64PruneTipsBase, r, f, m, fs⟩ (V.tips.list.map (·, 40) ++ pruneParts K V r)
        fun _ fin => ∃ T, Pruned p H S K V k r m T fin ∧
          ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have object : Owned (reads p) (writes p) 8 (K.state + 160#64, 40) := here.tips.object
  have front : readLE m (K.state + 176#64) 8 = V.tips.list.headD (K.state + 160#64) := by
    have := here.tips.tree.first
    rwa [BitVec.add_assoc] at this
  have clear := (here.below.2.2.2.1 _ (.head _)).mono part
  obtain ⟨x, ys, order⟩ : ∃ x ys, V.tips.list = x :: ys := by
    obtain ⟨y, mem, _⟩ := rest
    exact List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem)
  rw [order, List.headD_cons] at front
  have ahead : x ≠ K.state + 160#64 := fun same =>
    (List.nodup_cons.mp here.tips.nodup).1 (by simp [order, ← same])
  have code' := code.chain .pruneTips
  x_run code'
  rw [ite_eq_right ahead]
  x_run code' 146
  refine leads_pause (known := fun heap => Changes [(r 4 - 48#64, 48)] m heap ∧
    PruneSaved p fs r m heap) ⟨by region, code, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro heap ⟨stores, saved⟩
  have low : Part (r 4 - 48#64, 48) (r 4 - 4168#64, 4168) := by region
  have wide : Part (r 4 - 4168#64, 4168) (r 4 - 4168#64, 4176) := .head (by decide)
  have quiet : Since H [] [(r 4 - 48#64, 48)] 0 m heap := .changes stores
    (List.forall_mem_singleton.mpr (used_part (here.used S (.head _))
      ((low.trans wide).trans part)))
  exact prune_loop (T := V.tips) ⟨host, cover, link, stack, top, part, last, known⟩
    ⟨⟨saved, here.quiet quiet (List.forall_mem_singleton.mpr ((low.trans wide).trans part)), [],
      rfl, by simp, quiet.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)⟩,
      ⟨by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact⟩, rest⟩ (by x_fact) order

end BtcLean.Impl.ISA.X86.Chain
