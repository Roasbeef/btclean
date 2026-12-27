import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Removed
import BtcLean.Impl.ISA.RV64.Chain.EraseNodes
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionSteps

/-!
  # The removal of worse candidates in Core on RV64

  When the node has a new tip, `PruneBlockIndexCandidates` removes the candidates that come before
  the tip.

  Checked claims:
  * `leads_pruneTips`: the set keeps exactly the candidates that do not come before the tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {S : Word × Nat} {cell k x : Word}
  {K : ChainPlace} {V : ChainView} {T : Shape} {r u : Nat → Word} {m heap : Memory}
  {ys : List Word}

/-- A set in memory has less than `2 ^ 64` nodes. -/
theorem set_small {h : Word} {key : Word → Word} (set : NodesAt p H h T key m) :
    T.list.length < 2 ^ 64 := by
  have nodup : ((h :: T.list).map BitVec.toNat).Nodup :=
    set.nodup.map fun _ _ same => BitVec.eq_of_toNat_eq same
  have inside : (h :: T.list).map BitVec.toNat ⊆ List.range (2 ^ 64) := fun n mem => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr x.isLt
  have := (nodup.subperm inside).length_le
  rw [List.length_map, List.length_range, List.length_cons] at this
  omega

/-- What the function may change, apart from the nodes that it returns. -/
abbrev pruneParts (K : ChainPlace) (V : ChainView) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4176#64, 4176) :: setParts (K.state + 160#64) V.tips.list

/-- The tree `T` has the last candidates. The program has returned the others, which come before
the entry `k`. -/
def Pruned (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (K : ChainPlace) (V : ChainView)
    (k : Word) (r : Nat → Word) (m : Memory) (T : Shape) (fin : Memory) : Prop :=
  SelectionAt p H S K { V with tips := T } fin ∧ ∃ xs, V.tips.list = xs ++ T.list ∧
    (∀ x ∈ xs, K.tree.ranks.Less (V.key x) k) ∧
      Since H (xs.map (·, 40)) (pruneParts K V r) 0 m fin

/-- The saved registers. -/
private def PruneSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 72#64) 8 = readLE heap cell 8

/-- They survive a step that keeps the frame. -/
private theorem PruneSaved.copied (saved : PruneSaved p lib cell r m) (same : Frozen p m heap)
    (frame : Copy m heap (r 2 - 80#64) (r 2 - 80#64) 80) : PruneSaved p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, sg⟩ := saved
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The registers between two rounds. -/
private def PruneRegs (cell : Word) (K : ChainPlace) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 80#64 ∧ u 9 = K.state ∧ u 19 = K.state + 160#64 ∧ u 20 = r 2 - 80#64 ∧ u 21 = cell ∧
    Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The return of the function. The set is not empty. -/
private theorem prune_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176))
    (saved : PruneSaved p lib cell r heap) (regs : PruneRegs cell K r u)
    (done : Pruned p H S K V k r m T heap) (some : x ∈ T.list)
    (rest : ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k) :
    Leads p lib ⟨coreRV64PruneTipsBase + 146#64, u, heap⟩
      (Handed H ⟨coreRV64PruneTipsBase, r, m⟩ (V.tips.list.map (·, 40) ++ pruneParts K V r)
        fun _ fin => ∃ T, Pruned p H S K V k r m T fin ∧
          ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k) := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, sg⟩ := saved
  obtain ⟨u2, u9, u19, u20, u21, kept⟩ := regs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have object := done.1.tips.object
  have count : readLE heap (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length := done.1.count
  have code' := code.chain .pruneTips
  have more : BitVec.ofNat 64 T.list.length ≠ 0#64 := fun none => by
    have := congrArg BitVec.toNat none
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (set_small done.1.tips)] at this
    exact List.ne_nil_of_mem some (List.eq_nil_of_length_eq_zero this)
  rv_run code'
  rw [ite_eq_right more]
  rv_run code'
  have keeps : H.Keeps (V.tips.list.map (·, 40) ++ pruneParts K V r) m heap := by
    obtain ⟨_, xs, order, _, step⟩ := done
    refine step.keeps.parts fun q mem => ⟨q, ?_, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · refine List.mem_append_left _ (List.map_subset _ ?_ mem)
      rw [order]
      exact List.subset_append_left _ _
    · exact List.mem_append_right _ mem
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) keeps ⟨T, done, rest⟩

/-- What the loop needs at the start of a round. -/
private structure PruneRound (p : Permissions) (lib : Library) (H : Heap (Data p))
    (S : Word × Nat) (cell : Word) (K : ChainPlace) (V : ChainView) (k : Word) (r : Nat → Word)
    (m : Memory) (T : Shape) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : PruneSaved p lib cell r heap
  /-- The registers. -/
  regs : PruneRegs cell K r u
  /-- The candidates so far. -/
  done : Pruned p H S K V k r m T heap
  /-- A candidate remains. -/
  rest : ∃ y ∈ T.list, ¬K.tree.ranks.Less (V.key y) k

/-- The end of the function. -/
private abbrev PruneEnd (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (K : ChainPlace)
    (V : ChainView) (k : Word) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64PruneTipsBase, r, m⟩ (V.tips.list.map (·, 40) ++ pruneParts K V r)
    fun _ fin => ∃ T, Pruned p H S K V k r m T fin ∧ ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k

set_option maxRecDepth 65536 in
/-- One round of the loop. The first candidate of the set is in the node `x`. -/
private theorem prune_round (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176))
    (part : Part (r 2 - 4176#64, 4176) S) (last : V.active.getLast? = some k) (known : k ∈ K.known)
    (round : PruneRound p lib H S cell K V k r m T u heap) (u18 : u 18 = x)
    (order : T.list = x :: ys)
    (next : ∀ {y zs T u heap}, ys = y :: zs → T.list = y :: zs → u 18 = y →
      PruneRound p lib H S cell K V k r m T u heap →
        Leads p lib ⟨coreRV64PruneTipsBase + 116#64, u, heap⟩ (PruneEnd p H S K V k r m)) :
    Leads p lib ⟨coreRV64PruneTipsBase + 116#64, u, heap⟩ (PruneEnd p H S K V k r m) := by
  obtain ⟨saved, regs, done, rest⟩ := round
  have ⟨here, xs, split, less, trail⟩ := done
  have ⟨host, code, s1, s8, s9, s18, s19, s20, s21, sg⟩ := saved
  have ⟨u2, u9, u19, u20, u21, kept⟩ := regs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have mem : x ∈ T.list := by simp [order]
  have object := here.tips.object
  have node := here.tips.own x mem
  have holds := here.tips.holds x mem
  have fields := here.fields
  have first := here.first
  obtain ⟨e, ending, some, shownTip, tipHere, tipGap⟩ := here.tip last
  have place : V.array + (e - V.array + 18446744073709551608#64) = e - 8#64 := by bv_decide
  rw [← place] at shownTip tipHere
  have code' := code.chain .pruneTips
  have entry := here.entries _ (here.known x mem)
  have tip := here.entries k known
  have low : Part (r 2 - 80#64 - 96#64, 96) (r 2 - 4176#64, 4176) := by region
  have slice (a : Word) : Part (a + 40#64, 104) (a, 152) :=
    .at_ (s := (a, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
  have clear (a : Word) (mem : a ∈ K.known) : Apart (r 2 - 80#64 - 96#64, 96) (a + 40#64, 104) :=
    ((here.below.2.2.2.2.2 a mem).mono (low.trans part)).mono_right (slice a)
  have clearX := clear _ (here.known x mem)
  have clearK := clear k known
  rv_run code' 50
  rw [ite_eq_right some]
  rv_run code' 50
  rv_call (leads_rankCompare (a := V.key x) (b := k) (R := K.tree.ranks) host code.header code.uint
    (one := entry.rank) (two := tip.rank)) with v heap1 step1 v10
  have code' := code.chain .pruneTips
  have quiet : Since H [] [(r 2 - 80#64 - 96#64, 96)] 0 heap heap1 := .changes step1
    (List.forall_mem_singleton.mpr (used_part (here.used S (.head _)) (low.trans part)))
  have here1 := here.quiet quiet (List.forall_mem_singleton.mpr (low.trans part))
  have mine : Span p.writable (r 2 - 80#64 - 96#64) 96 := by region
  have saved1 : PruneSaved p lib cell r heap1 := saved.copied (changes_frozen step1
    (List.forall_mem_singleton.mpr mine)) (changes_copy step1
      (List.forall_mem_singleton.mpr (by region)))
  have trail1 : Since H (xs.map (·, 40)) (pruneParts K V r) 0 m heap1 := trail.after quiet
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, low⟩))
  have regs1 : PruneRegs cell K r v :=
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  rv_run code' 68 146
  by_cases worse : K.tree.ranks.Less (V.key x) k
  swap
  · rw [flag, decide_eq_false worse, ite_eq_left (by decide)]
    refine prune_exit link stack saved1 regs1 ⟨here1, xs, split, less, trail1⟩ mem fun y inside =>
      ?_
    rw [order] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact worse
    · have sorted : T.list.Pairwise fun x y => K.tree.ranks.Less (V.key x) (V.key y) := here.sorted
      rw [order] at sorted
      exact fun under => worse
        (K.tree.ranks.less_trans ((List.pairwise_cons.mp sorted).1 y inside) under)
  rw [flag, decide_eq_true worse, ite_eq_right (by decide)]
  have ⟨u2, u9, u19, u20, u21, kept⟩ := regs1
  have nodes := here1.tips
  have object := nodes.object
  have live : K.state + 160#64 ≠ 0#64 := host.live (by region)
  have code' := code.chain .pruneTips
  rv_run code'
  rv_call (leads_treeNext (t := T) (h := K.state + 160#64) (xs := []) (x := x) (ys := ys)
    code.index (tree := nodes.tree) (nodup := nodes.nodup) (shown := nodes.shown) (live := live)
    (split := order)) with w heap2 changes2 w10
  obtain rfl : heap1 = heap2 := .symm <| funext fun a => changes2 a fun _ mem => nomatch mem
  have low2 : Part (r 2 - 80#64 - 4096#64, 4096) (r 2 - 4176#64, 4176) := by region
  have gap : ∀ q ∈ setParts (K.state + 160#64) T.list, Apart (r 2 - 4176#64, 4176) q := fun q mem =>
    (here1.below.2.2.2.1 q mem).mono part
  have apart := fun q mem => (gap q mem).mono low2
  have movable (w : Nat → Word) (w2 : w 2 = r 2 - 80#64) :
      Movable p (w 2 - 4096#64, 4096) ((K.state + 160#64) :: T.list) := by
    rw [w2]
    exact nodes.movable apart
  have code' := code.chain .pruneTips
  rv_run code'
  rv_call (leads_treeUnlink (t := T) (h := K.state + 160#64) (xs := []) (x := x) (ys := ys)
    cover.unlink (tree := nodes.tree) (own := movable _ ?_) (order := order)) with c heap3 linked
    result
  obtain ⟨c10, T', tree, order'⟩ := result
  have taken : H.Owned heap1 (r 2 - 4176#64) 4176 := used_part (here1.used S (.head _)) part
  obtain ⟨_, _, block, _⟩ := nodes.unlinked linked tree order order' (used_part taken low2) apart
  have code' := code.chain .pruneTips
  rv_run code'
  rv_heap (leads_delete (H := H) (n := 40) cover.heaps) with q heap4 after others gone
  obtain ⟨nodes4, step4, count4⟩ := nodes.freed linked tree order order' (used_part taken low2)
    apart gone
  have frame : Part (r 2 - 80#64, 80) (r 2 - 4176#64, 4176) := by region
  have far := fun q inside => (gap q inside).symm.mono_right frame
  have mine : Span p.writable (r 2 - 80#64 - 4096#64) 4096 := by region
  have saved4 : PruneSaved p lib cell r heap4 := by
    refine saved1.copied (Frozen.trans (changes_frozen linked ?_) after) fun _ lt =>
      step4.keeps.byte (used_part taken frame) (fun q inside => ?_) lt
    · refine List.forall_mem_cons.mpr ⟨mine, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact ((movable v u2).own y one).write
    · rcases List.mem_append.mp inside with inside | inside
      · rw [List.mem_singleton.mp inside]
        exact (far _ (node_part mem)).reads
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact (show Apart (r 2 - 80#64 - 4096#64, 4096) (r 2 - 80#64, 80) by region).reads
        · exact (far _ inside).reads
  have count : readLE heap4 (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length := by
    have old : readLE heap1 (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length := here1.count
    rw [BitVec.add_assoc] at count4
    rv_fact
  have code' := code.chain .pruneTips
  rv_run code'
  obtain ⟨y, zs, rfl⟩ : ∃ y zs, ys = y :: zs := by
    obtain ⟨y, inside, better⟩ := rest
    rw [order] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact absurd worse better
    · exact List.exists_cons_of_ne_nil (List.ne_nil_of_mem inside)
  replace order' : T'.list = y :: zs := order'
  have ahead : y ≠ K.state + 160#64 := fun same =>
    (List.nodup_cons.mp nodes.nodup).1 (by simp [order, ← same])
  rw [List.headD_cons, ite_eq_right ahead]
  have fewer : readLE heap1 (K.state + 192#64) 8 + 18446744073709551615#64 =
      BitVec.ofNat 64 T'.list.length := by
    rw [show readLE heap1 (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length from here1.count,
      order, order', List.length_cons, BitVec.ofNat_add _ 1, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [fewer]
  refine leads_pause (known := fun fin => Changes [(K.state + 192#64, 8)] heap4 fin ∧
    readLE fin (K.state + 192#64) 8 = BitVec.ofNat 64 T'.list.length)
      ⟨by region, by rv_fact⟩ ?_
  rintro fin ⟨stores, count5⟩
  have place : K.state + 160#64 + 32#64 = K.state + 192#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨nodes5, step5⟩ := nodes4.counted (by rwa [place])
  have step := step4.after step5
    (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
  have own : Span p.writable (K.state + 192#64) 8 := by region
  have slice : Part (K.state + 192#64, 8) (K.state + 160#64, 40) := by region
  have saved5 : PruneSaved p lib cell r fin := saved4.copied
    (changes_frozen stores (List.forall_mem_singleton.mpr own))
    (changes_copy stores (List.forall_mem_singleton.mpr ((far _ (.head _)).mono slice)))
  have code' := (saved5.2.1).chain .pruneTips
  rv_run code' 116
  refine next rfl order' (by rv_fact; rfl) ⟨saved5, ?_, ⟨here1.fewer (low2.trans part)
    (List.forall_mem_singleton.mpr ⟨x, mem, rfl⟩) ?_ nodes5 (by rwa [place]) step, xs ++ [x], ?_,
      ?_, ?_⟩, ?_⟩
  · exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  · rw [order', order]
    exact List.sublist_cons_self _ _
  · rw [split, order, order', List.append_assoc]
    rfl
  · exact List.forall_mem_append.mpr ⟨less, List.forall_mem_singleton.mpr worse⟩
  · rw [List.map_append]
    refine trail1.both (step.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, low2⟩, fun q inside =>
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
private theorem prune_loop (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176))
    (part : Part (r 2 - 4176#64, 4176) S) (last : V.active.getLast? = some k) (known : k ∈ K.known)
    (round : PruneRound p lib H S cell K V k r m T u heap) (u18 : u 18 = x)
    (order : T.list = x :: ys) :
    Leads p lib ⟨coreRV64PruneTipsBase + 116#64, u, heap⟩ (PruneEnd p H S K V k r m) := by
  induction ys generalizing x T u heap with
  | nil => exact prune_round cover link stack part last known round u18 order fun eq => nomatch eq
  | cons y zs loop =>
    refine prune_round cover link stack part last known round u18 order
      fun eq order' u18' more => ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact loop more u18' order'

set_option maxRecDepth 65536 in
/-- `PruneBlockIndexCandidates` removes the candidates of the `Chainstate` at A0 that come before
the tip `k`. One candidate does not come before it. -/
theorem leads_pruneTips (host : Host p lib cell m) (code : ChainCode p m) (cover : TipCover p lib H)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176))
    (part : Part (r 2 - 4176#64, 4176) S) (r10 : r 10 = K.state) (here : SelectionAt p H S K V m)
    (last : V.active.getLast? = some k) (known : k ∈ K.known)
    (rest : ∃ x ∈ V.tips.list, ¬K.tree.ranks.Less (V.key x) k) :
    Leads p lib ⟨coreRV64PruneTipsBase, r, m⟩
      (Handed H ⟨coreRV64PruneTipsBase, r, m⟩ (V.tips.list.map (·, 40) ++ pruneParts K V r)
        fun _ fin => ∃ T, Pruned p H S K V k r m T fin ∧
          ∀ x ∈ T.list, ¬K.tree.ranks.Less (V.key x) k) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have object := here.tips.object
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
  rv_run code'
  rw [ite_eq_right ahead]
  rv_run code' 116
  refine leads_pause (known := fun heap => Changes [(r 2 - 80#64, 80)] m heap ∧
    PruneSaved p lib cell r heap) ⟨by region, host, code, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro heap ⟨stores, saved⟩
  have low : Part (r 2 - 80#64, 80) (r 2 - 4176#64, 4176) := by region
  have quiet : Since H [] [(r 2 - 80#64, 80)] 0 m heap := .changes stores
    (List.forall_mem_singleton.mpr (used_part (here.used S (.head _)) (low.trans part)))
  refine prune_loop (T := V.tips) cover link stack part last known ⟨saved, ?_,
    ⟨here.quiet quiet (List.forall_mem_singleton.mpr (low.trans part)), [], rfl, by simp,
      quiet.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)⟩, rest⟩ (by rv_fact) order
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

end BtcLean.Impl.ISA.RV64.Chain
