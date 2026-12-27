import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.HoldCalls
import BtcLean.Impl.ISA.RV64.Chain.HoldNodesStart
import BtcLean.Impl.ISA.RV64.Chain.HoldView
import BtcLean.Impl.ISA.RV64.Chain.SwitchFlags

/-!
  # btcd's connectBestChain asks for the blocks of a reorganization

  Checked claims:
  * `HoldRun.host`: the function keeps new objects that it only reads.
  * `nodes_split`: the lists, the set of changed nodes and the status behind both results.
  * `HoldRun.restore`: the state behind a call that renews the set of changed nodes.
  * `HoldRun.nodes`: `getReorganizeNodes` returns the nodes of both branches, or it marks the
    nodes above an invalid one and returns two empty lists.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n hs : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop}

/-- What getReorganizeNodes does with `k` nodes above the fork on the best chain and `n` nodes
above the fork on the other branch, whose last node is `y`. The nodes have the status `W`, and
the database does not have the nodes `K` yet. -/
def NodesSplit (S : Given) (W W' : Word → Word) (K K' : Finset Word) (t y : Word) (k n : Nat)
    (vs ws : List Word) : Prop :=
  ((∀ i, i = 1 ∨ i < n → W (back S y i) &&& 12#64 = 0#64) ∧ W' = W ∧ K' = K ∧
    vs = descend S t k ∧ ws = climb S y n) ∨
  ∃ i, (i = 1 ∨ i < n) ∧ W (back S y i) &&& 12#64 ≠ 0#64 ∧ W' = raise W (climb S y i) 8#64 ∧
    K' = K ∪ (climb S y i).toFinset ∧ vs = [] ∧ ws = []

/-- The function keeps the new objects `hs` and only reads them. -/
theorem HoldRun.host (run : HoldRun G V C S H f n s t l W c depth e q m)
    (held : ∀ r ∈ hs, Held G H.sp m r) (far : ∀ r ∈ hs, Away r (holdRanges H.i H.v f))
    (off : ∀ r ∈ hs, Away r s.ranges) :
    HoldRun G V C S (H.hosting hs m) f n s t l W c depth e q m := by
  obtain ⟨⟨now, pool, fresh, site, off', apart, clear, quiet, top, thread, index⟩, coins⟩ := run
  refine ⟨⟨{ now with held := fun r mem => ?_ }, { pool with away := fun r mem u at_ => ?_ },
    fresh, site, off', apart, fun r mem => ?_, fun r _ _ _ => rfl, top, thread, index⟩, coins⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact now.held r (List.mem_append_left _ mem)
    · exact (List.mem_append.mp mem).elim (held r)
        fun mem => now.held r (List.mem_append_right _ mem)
  · rcases List.mem_append.mp at_ with at_ | at_
    · exact pool.away r mem u (List.mem_append_left _ at_)
    · exact (List.mem_append.mp at_).elim (fun at_ => (off u at_ r mem).symm)
        fun at_ => pool.away r mem u (List.mem_append_right _ at_)
  · exact (List.mem_append.mp mem).elim (far r) (clear r)

/-- The two results of getReorganizeNodes: the lists, the set, and the status of the nodes. -/
theorem nodes_split {heap : Memory} {i v y D L : Word} {a : List BlockHeader} {j : Nat}
    (held : BestIndex G V S m i v s t l W) (lib : IndexLibrary G V) (chain : ChainAt G S y a)
    (two : 2 ≤ a.length) (status : ∀ i < a.length, (back S y i + 112#64, 1) ∈ s.status)
    (map : Same (i + 56#64, 8) m heap)
    (result : ((∀ i, i = 1 ∨ i < a.length - j → Clean m (back S y i)) ∧
        (∀ r ∈ nodeRanges v s ++ s.marks, Same r m heap) ∧ ∃ ds ls, NewLists G m heap D L ds ls
          (descend S t (l.length - j)) (climb S y (a.length - j))) ∨
      ∃ i', (i' = 1 ∨ i' < a.length - j) ∧ NodesMarked G S V y (readLE m (i + 56#64) 8)
        (nodeRanges v s) s.marks s.dirty m heap D L i')
    (keep : ∀ r ∈ s.marks, Fresh G m heap s.marks r)
    (away : ∀ r ∈ s.marks, Away r (nodeRanges v s))
    (far : ∀ r ∈ s.marks, ∀ u, Fresh G m heap [] u → Apart r u) :
    ∃ ds ls vs ws hs' K' W', NewLists G m heap D L ds ls vs ws ∧
      NodesSplit S W W' s.dirty K' t y (l.length - j) (a.length - j) vs ws ∧
      (∀ r ∈ hs', Fresh G m heap s.marks r ∧ Away r (nodeRanges v s) ∧
        Away r (listRanges D L ds ls)) ∧
      V.marks heap (readLE heap (i + 56#64) 8) hs' K' ∧
      (∀ x ∈ K', (x + 112#64, 1) ∈ s.status ∧ ∃ h r, ChainAt G S x (h :: r)) ∧
      (∀ x, (x + 112#64, 1) ∈ s.status → readLE heap (x + 112#64) 1 = W' x) ∧
      Same (s.array, 8 * s.room) m heap ∧ Same (v + 8#64, 24) m heap := by
  have small {i : Nat} (lt : i = 1 ∨ i < a.length - j) : i < a.length := by omega
  have value {i : Nat} (lt : i = 1 ∨ i < a.length - j) :=
    held.status _ (status i (small lt))
  rcases result with ⟨clean, same, ds, ls, lists⟩ | ⟨i, lt, mark⟩
  · refine ⟨ds, ls, _, _, s.marks, s.dirty, W, lists, .inl ⟨fun i lt => ?_, rfl, rfl, rfl,
      rfl⟩, fun r mem => ⟨keep r mem, away r mem, fun u one => far r mem u (lists.fresh u ?_)⟩, ?_,
      held.dirty,
      fun x mem => ?_, same _ ?_, same _ ?_⟩
    · rw [← value lt]
      exact clean i lt
    · simp only [listRanges, List.cons_append, List.mem_cons, List.mem_append] at one ⊢
      tauto
    · rw [map.read .refl]
      exact lib.marks_same held.marks fun r mem => same r (List.mem_append_right _ mem)
    · refine ((same _ (List.mem_append_left _ ?_)).read .refl).trans (held.status x mem)
      exact .tail _ (.tail _ mem)
    · exact List.mem_append_left _ (.tail _ (.head _))
    · exact List.mem_append_left _ (.head _)
  · obtain ⟨hs', marks', new⟩ := mark.changed
    have other {u : Word × Nat} (mem : u ∈ nodeRanges v s) (ne : u.2 ≠ 1) : Same u m heap :=
      mark.other u mem fun b _ eq => ne (by rw [eq])
    refine ⟨[], [], [], [], hs', _, raise W (climb S y i) 8#64, mark.lists, .inr ⟨i, lt,
      fun eq => mark.bad ((congrArg (· &&& 12#64) (value lt)).trans eq), rfl, rfl, rfl, rfl⟩,
      fun r mem => ⟨(new r mem).1, (new r mem).2.1, (new r mem).2.2⟩, ?_, fun x mem => ?_,
      fun x mem => ?_, other (.tail _ (.head _)) (by dsimp only; omega),
      other (.head _) (show (24 : Nat) ≠ 1 by decide)⟩
    · rw [map.read .refl]
      exact marks'
    · rcases Finset.mem_union.mp mem with mem | mem
      · exact held.dirty x mem
      · obtain ⟨o, less, rfl⟩ := mem_climb.mp (List.mem_toFinset.mp mem)
        have lt' : o < a.length := less.trans (small lt)
        refine ⟨status o lt', ?_⟩
        have rest := chain.drop lt'.le
        rw [List.drop_eq_getElem_cons lt'] at rest
        exact ⟨_, _, rest⟩
    · by_cases one : x ∈ climb S y i
      · rw [mark.marked x one, held.status x mem, raise, ite_eq_left one]
      · rw [raise_out one, ← held.status x mem]
        refine (mark.other _ (.tail _ (.tail _ mem)) fun b at_ eq => ?_).read .refl
        exact one (add_right_cancel (congrArg Prod.fst eq) ▸ at_)

/-- The state behind a call that may renew the set of changed nodes and that may change the
status of nodes. -/
theorem HoldRun.restore {heap : Memory} {q' : Nat → Word} {W' : Word → Word} {K : Finset Word}
    {e' : Nat} (run : HoldRun G V C S H f n s t l W c depth e q m) (coins : CoinLibrary G V C H.b)
    (after : Now G S H.entry H.sp depth (holdRanges H.i H.v f ++ s.ranges)
      (holdRanges H.i H.v f ++ H.kept ++ s.ranges) n e' heap)
    (out : ∀ r ∈ H.kept, Same r m heap) (cash : ∀ r ∈ s.coins, Same r m heap)
    (lock : LockAt heap (H.i + 24#64) 0#64 0#64 0#64) (unlocked : readLE heap H.v 4 = 0#64)
    (view : Same (H.v + 8#64, 24) m heap) (array : Same (s.array, 8 * s.room) m heap)
    (marks : V.marks heap (readLE heap (H.i + 56#64) 8) hs K)
    (dirty : ∀ x ∈ K, (x + 112#64, 1) ∈ s.status ∧ ∃ h r, ChainAt G S x (h :: r))
    (status : ∀ x, (x + 112#64, 1) ∈ s.status → readLE heap (x + 112#64) 1 = W' x)
    (new : ∀ r ∈ hs, Fresh G m heap s.marks r) (top' : q' 2 = H.sp) (thread' : q' 27 = G.thread) :
    HoldRun G V C S H f n { s with marks := hs, dirty := K } t l W' c depth e' q' heap := by
  obtain ⟨⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, held⟩, coin⟩ := id run
  have both := now.with_pool pool
  have joined {r : Word × Nat} (mem : r ∈ hs) := Now.join both after (new r mem)
    (fun o one => ⟨o, List.mem_append_right _ (BestStore.marks_sub one), .refl⟩)
    fun o one => ⟨o, List.mem_append_right _ (BestStore.marks_sub one), .refl⟩
  refine ⟨⟨after.drop_pool, ⟨fun r mem => ?_, fun r mem => ?_, fun r mem => ?_,
    fun r mem => ?_⟩, fun r mem => ?_, site, off, apart, clear,
    same_all quiet out, top', thread', ?_⟩, ?_⟩
  · rcases BestStore.mem_remark.mp mem with mem | mem
    · exact (joined mem).able r (.head _)
    · exact pool.able r (BestStore.rest_sub mem)
  · rcases BestStore.mem_remark.mp mem with mem | mem
    · exact (joined mem).held r (.head _)
    · exact after.held r (List.mem_append_right _ (BestStore.rest_sub mem))
  · rcases BestStore.mem_remark.mp mem with mem | mem
    · exact (joined mem).mine r (.head _)
    · exact pool.mine r (BestStore.rest_sub mem)
  · rcases BestStore.mem_remark.mp mem with mem | mem
    · exact both.away (new r mem) (fun u one => ⟨u, List.mem_append_left _ one, .refl⟩)
        fun o one => pool.away o (BestStore.marks_sub one)
    · exact pool.away r (BestStore.rest_sub mem)
  · rcases BestStore.mem_remark.mp mem with mem | mem
    · exact (new r mem).chain (fun o one => fresh o (BestStore.marks_sub one)) now.live
    · exact (fresh r (BestStore.rest_sub mem)).last (after.held r (List.mem_append_right _
        (BestStore.rest_sub mem)))
  · refine held.remark lock unlocked view array marks dirty status (fun r mem => ?_)
      fun r mem => ?_
    · exact both.away (new r mem) (fun u one => ⟨u, List.mem_append_right _
        (BestStore.rest_sub one), .refl⟩) fun o one => held.near o one
    · exact (new r mem).off now.world fun o one => held.off o (BestStore.marks_sub one)
  · exact coins.same coin cash

/-- New lists are lists that the caller can read. -/
theorem new_switch {heap : Memory} {D L : Word} {ds ls vs ws : List Word}
    (h : NewLists G m heap D L ds ls vs ws) : SwitchLists G heap D L ds ls vs ws ∧
      ∀ r ∈ listRanges D L ds ls, Fresh G m heap [] r := by
  have all {r : Word × Nat} (mem : r ∈ listRanges D L ds ls) :
      r ∈ (D, 48) :: elements ds ++ (L, 48) :: elements ls := by
    simp only [listRanges, List.cons_append, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have fresh (r : Word × Nat) (mem : r ∈ listRanges D L ds ls) := h.fresh r (all mem)
  exact ⟨⟨h.one, h.two, fun r mem => (h.owned r (all mem)).toShown,
    (fresh _ (.head _)).ne_zero (by decide),
      (fresh _ (.tail _ (.head _))).ne_zero (by decide)⟩, fresh⟩

/-- `getReorganizeNodes` returns the nodes of both branches, or it marks the nodes above an
invalid one and returns two empty lists. -/
theorem HoldRun.nodes {y : Word} {a : List BlockHeader} {j : Nat}
    (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (type : Constant S btcdRV64ListTypeBase btcdRV64ListType)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (locks : Linked G.p BtcdLockRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (arg : q 10 = H.b) (node : q 11 = y) (chain : ChainAt G S y a) (fork : ForkAt S y a t l j)
    (pos : 0 < j) (two : 2 ≤ a.length)
    (status : ∀ i < a.length, (back S y i + 112#64, 1) ∈ s.status) (link : (q 1).toNat % 2 = 0)
    (cheap : nodesCost G V s.dirty.card (a.length - j) (l.length - j) ≤ e)
    (next : ∀ D L ds ls vs ws K hs W' q' heap, (q' 10 = D ∧ q' 11 = L ∧
        SwitchLists G heap D L ds ls vs ws ∧
        NodesSplit S W W' s.dirty K t y (l.length - j) (a.length - j) vs ws) →
      HoldRun G V C S (H.hosting (listRanges D L ds ls) heap) f n
        { s with marks := hs, dirty := K } t l W' c depth
        (e - nodesCost G V s.dirty.card (a.length - j) (l.length - j)) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BestNodesBase, q, m⟩ post := by
  obtain ⟨⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, held⟩, coin⟩ := id run
  obtain ⟨ready, both, sub, able, away, single, bytes, far, spots⟩ :=
    run.toHoldState.nodesStart args deep link cheap
  subst node
  have call := leads_reorganizeNodes rt lib type elem code jumps locks index views
    (K := s.dirty) (p := s.array) (cap := s.room) (i := H.i) (v := H.v) ready able away
    (by rw [arg]; exact site) (by rw [top]; region) held.lock held.free single bytes far rfl
    held.marks spots held.array chain held.view fork pos two fun i lt =>
      .tail _ (.tail _ (status i lt))
  refine leads_go both call .refl top thread sub cheap
    fun q' heap top' thread' was after _ spares ⟨lock, unlocked, result⟩ frozen => ?_
  rw [top] at spares
  obtain ⟨map, out, cash, frame⟩ := run.toHoldState.nodesSpares args spares
  have live {r : Word × Nat} (mem : r ∈ s.marks) :=
    after.held r (List.mem_append_right _ (BestStore.marks_sub mem))
  obtain ⟨ds, ls, vs, ws, hs', K', W', lists, split, new, marks', dirty', status', array',
    view'⟩ := nodes_split (y := q 11) held lib chain two status map result
      (fun r mem x hit => ⟨(pool.able r (BestStore.marks_sub mem) x hit).1,
        (pool.able r (BestStore.marks_sub mem) x hit).2.1, (live mem x hit).live,
          fun _ => ⟨r, mem, hit⟩⟩)
      far (fun r mem u fresh => (both.away fresh (l' := [r]) (List.forall_mem_singleton.mpr
        ⟨r, List.mem_append_right _ (BestStore.marks_sub mem), .refl⟩) (fun _ mem => nomatch mem)
          r (.head _)).symm)
  obtain ⟨lists, fresh'⟩ := new_switch lists
  have rebuilt := run.restore (q' := q') coins after out cash lock unlocked view' array' marks'
    dirty' status' (fun r mem => (new r mem).1) top' thread'
  refine next _ _ ds ls vs ws K' hs' W' q' heap ⟨rfl, rfl, lists, split⟩
    (rebuilt.host (fun r mem => ?_) (fun r mem => ?_) fun r mem => ?_) frame frozen
  · exact ((fresh' r mem).lasting now.world fun _ mem => nomatch mem).held after.stack.high
  · exact both.away (fresh' r mem) (fun u one => ⟨u, List.mem_append_left _
      (List.mem_append_left _ one), .refl⟩) fun _ mem => nomatch mem
  · intro u one
    rcases BestStore.mem_remark.mp one with one | one
    · exact ((new u one).2.2 r mem).symm
    · exact both.away (fresh' r mem) (l' := s.rest) (fun u one => ⟨u, List.mem_append_right _
        (BestStore.rest_sub one), .refl⟩) (fun _ mem => nomatch mem) u one

end BtcLean.Impl.ISA.RV64.Chain
