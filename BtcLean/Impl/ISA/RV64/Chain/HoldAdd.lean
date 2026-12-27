import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexAdd
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Fewer
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.Weaken
import BtcLean.Impl.ISA.RV64.Chain.HoldGrant

/-!
  # A new node in the maps of btcd's block index

  Checked claims:
  * `HoldRun.add`: `AddNode` adds a node to the map and to the set of changed nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms ks : List (Word × Nat)} {s : BestStore} {t x : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {g : List (BitVec 8) → Word} {h : BlockHeader} {a : List BlockHeader}

set_option maxRecDepth 65536 in
/-- `AddNode` adds the node `x` to the index. The map may move to other ranges. -/
theorem HoldRun.add (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins' : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 88 ≤ depth)
    (grants : Grants G S H ms) (kept : ∀ r ∈ ks, r ∈ H.kept) (first : ∀ r ∈ ms, r ∈ H.old)
    (far : ∀ r ∈ ms, Away r ks) (far' : ∀ r ∈ ms, Away r s.ranges)
    (own : Within S.I (H.i + 48#64, 8)) (nodes : V.nodes m (S.data (H.i + 48#64)) ms g k)
    (arg : q 10 = H.i) (node : q 11 = x) (mem : (x + 112#64, 1) ∈ s.status)
    (chain : ChainAt G S x (h :: a)) (link : (q 1).toNat % 2 = 0)
    (cheap : V.total k + V.total s.dirty.card ≤ e)
    (next : ∀ ms' hs q' heap, V.nodes heap (S.data (H.i + 48#64)) ms'
          (Function.update g (hashKey h.hash) x) (k + 1) ∧
        Pool G S H.entry H.sp (holdRanges H.i H.v f ++ ks) ms' heap ∧
        (∀ r ∈ ms', Fresh G H.entry.mem heap H.old r ∧ Off G r ∧
          Away r (BestStore.ranges { s with marks := hs, dirty := insert x s.dirty })) →
      HoldRun G V C S { H with kept := ks } f n { s with marks := hs, dirty := insert x s.dirty } t
        l W c depth (e - (V.total k + V.total s.dirty.card)) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexAddBase, q, m⟩ post := by
  have maps := run.toHoldState.grants_pool grants far
  have clear := run.clear
  have quiet := run.quiet
  obtain ⟨⟨now, pool, fresh, site, off, apart, -, -, top, thread, index⟩, held⟩ := run
  have sub : Covered (holdRanges H.i H.v f ++ ks) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append.mpr ((List.mem_append.mp mem).imp_right (kept r)), .refl⟩
  replace now := now.less (fun r mem => ⟨r, mem, .refl⟩) sub (fun r mem => ⟨r, mem, .refl⟩) le_rfl
    le_rfl
  replace pool := pool.less sub
  have object := site.object
  have hash := chain.1.hash
  have shownNode := chain.1.shown
  have inHash : Within S.I (x + 16#64, 32) := by
    have := hash.own
    rwa [h.hash.2] at this
  have key : keyAt m (x + 16#64) 32 = hashKey h.hash := hashKey_at fun j lt =>
    (now.world.still _ (hash.own _ (hits_offset lt))).trans (hash.value j lt)
  have map : readLE m (H.i + 48#64) 8 = S.data (H.i + 48#64) :=
    read_agree fun y hit => now.world.still y (own y hit)
  obtain ⟨one, two, three, four⟩ := (show HoldState G V S _ f n s t l W depth e q m from
    ⟨now, pool, fresh, site, off, apart, fun r mem => clear r (kept r mem), fun r mem =>
      quiet r (kept r mem), top, thread, index⟩ : HoldState G V S { H with kept := ks } f n s t l W
        depth e q m).fixed args
  subst node
  have both := maps.join (pool.sub fun _ => BestStore.marks_sub)
  have near : ∀ r ∈ ms ++ s.marks, Away r s.rest := fun r mem =>
    (List.mem_append.mp mem).elim (fun mem u at_ => far' r mem u (BestStore.rest_sub at_))
      (index.near r)
  have wide : Covered [(H.sp + 8#64, 16), (H.i + 24#64, 24)] (holdRanges H.i H.v f) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
    obtain ⟨u, at_, part⟩ := args _ (.head _)
    exact ⟨u, .tail _ (.tail _ (.tail _ at_)), .trans (by region) part⟩
  have left {v : List (Word × Nat)} (h : Covered v (holdRanges H.i H.v f)) :
      Covered v (holdRanges H.i H.v f ++ ks) := fun r mem => by
    obtain ⟨u, at_, part⟩ := h r mem
    exact ⟨u, List.mem_append_left _ at_, part⟩
  have second : Covered [(H.i + 56#64, 8)] (holdRanges H.i H.v f) :=
    List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩
  have small : Apart (H.sp + 8#64, 16) (H.i + 24#64, 24) ∧
      Apart (H.sp + 8#64, 16) (H.i + 56#64, 8) := by
    have part : Part (H.sp + 8#64, 16) (holdArgs H.sp) := by region
    exact ⟨((one _ (.head _)).symm.mono part), ((two _ (.head _)).symm.mono part)⟩
  have args' : Part (H.sp + 8#64, 16) (holdArgs H.sp) := by region
  have view : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have a₁ := List.pairwise_cons.mp apart
  have locks' : Apart (H.i + 24#64, 24) (H.i + 56#64, 8) := a₁.1 _ (.head _)
  have ready := now.ready_pool (rs := [(H.sp + 8#64, 16), (H.i + 24#64, 24)])
    (qs := [(H.i + 56#64, 8)]) (d := G.deep + 48 + 40)
    (cost := V.total k + V.total s.dirty.card) both .refl link top thread wide (left wide)
    (left second) (by omega) cheap (by
      have := small.1
      have := small.2
      go_separate)
  have ready' := ((ready.input inHash).input own).smaller (l' := [(q 11 + 16#64, 32),
    (H.i + 48#64, 8), (H.i + 56#64, 8)] ++ (ms ++ s.marks)) fun r mem => ⟨r, by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem ⊢
      tauto, .refl⟩
  have call := leads_indexAdd rt lib jumps locks code (r := q) (by rw [top, arg]; exact ready')
    both.able (fun r mem => ?_) (by rw [top]; region) (by rw [arg]; exact object.toShown)
    (by rw [arg]; region) (by rw [arg]; exact index.lock) (by rw [arg]; exact map) rfl nodes
    (by rw [arg]; exact index.marks) (shown_prefix shownNode (by omega) rfl) key
    (fun r mem u at_ => ?_)
  · rw [top, arg] at call
    refine leads_renew now both (pool.sub fun _ => BestStore.rest_sub) near call .refl top thread
      wide (left wide) (left fun r mem => ⟨r, mem, .refl⟩) cheap
      fun q' heap top' thread' _ now still spares out frozen => ?_
    obtain ⟨renew, others, bytes, lock, ms', hs, nodes, marks, far₁, fresh₁, fresh₂⟩ := out
    obtain ⟨own', away, new⟩ := renew (ms' ++ hs) fun r mem => (List.mem_append.mp mem).elim
      (fun mem => (fresh₁ r mem).more (List.subset_append_left ..))
      fun mem => (fresh₂ r mem).more (List.subset_append_right ..)
    have maps' : ∀ r ∈ ms, Fresh G H.entry.mem m H.old r := fun r mem x hit =>
      ⟨(grants r mem).2.1 x hit |>.1, (grants r mem).2.1 x hit |>.2.1, (maps.held r mem x hit).live,
        fun _ => ⟨r, first r mem, hit⟩⟩
    have old : ∀ r ∈ ms' ++ hs, Fresh G H.entry.mem heap H.old r := fun r mem =>
      (new r mem).trace fun o one => (List.mem_append.mp one).elim
        (fun one => maps' o one) fun one => fresh o (BestStore.marks_sub one)
    have off' : ∀ r ∈ ms' ++ hs, Off G r := fun r mem => (new r mem).off now.first fun o one =>
      (List.mem_append.mp one).elim (fun one => (grants o one).2.2.1) fun one =>
        index.off o (BestStore.marks_sub one)
    have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ ks)
        (one : Apart r (H.sp + 8#64, 16)) (two : Apart r (H.i + 24#64, 24)) : Same r m heap :=
      fun x hit => spares r mem x hit (outside_iff.mpr fun u at_ other => by
        rcases List.mem_cons.mp at_ with rfl | at_
        · exact one x hit other
        · obtain rfl := List.mem_singleton.mp at_
          exact two x hit other)
    have a₂ := List.pairwise_cons.mp a₁.2
    have set : readLE heap (H.i + 56#64) 8 = readLE m (H.i + 56#64) 8 :=
      (same (.tail _ (.head _)) small.2.symm locks'.symm).read .refl
    have view' : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _)))
      (((three _ (.head _)).symm.mono args').symm) (a₁.1 _ (.tail _ (.head _))).symm
    have pool' := own'.join others
    refine next ms' hs q' heap ⟨nodes, own'.sub fun r mem => List.mem_append_left _ mem,
      fun r mem => ⟨old r (List.mem_append_left _ mem), off' r (List.mem_append_left _ mem),
        fun u at_ => ?_⟩⟩ ⟨⟨now, ?_, ?_, site, off, apart,
          fun r mem => clear r (kept r mem), same_all (fun r mem => quiet r (kept r mem))
          fun r mem => ?_, top', thread', ?_⟩, coins'.same held fun r mem => ?_⟩
        (fun r mem => ?_) frozen
    · exact (BestStore.mem_remark.mp at_).elim (far₁ r mem u)
        (away r (List.mem_append_left _ mem) u)
    · exact (own'.join others).sub fun r mem => List.mem_append.mpr
        ((BestStore.mem_remark.mp mem).imp_left (List.mem_append_right _))
    · intro r mem
      rcases BestStore.mem_remark.mp mem with mem | mem
      · exact old r (List.mem_append_right _ mem)
      · exact (fresh r (BestStore.rest_sub mem)).last (others.held r mem)
    · exact same (List.mem_append_right _ mem)
        (fun x hit other => four r mem _ (.head _) x hit (args' x other))
        (clear r (kept r mem) _ (.head _))
    · refine index.remark lock ((view'.read (by region)).trans index.free)
        (fun x hit => view' x (view x hit)) (bytes _ (.head _)) (by rw [set]; exact marks)
        (fun y mem' => ?_)
        (fun y mem' => ((bytes _ (BestStore.rest_status mem')).read .refl).trans
          (index.status y mem')) (fun r mem => away r (List.mem_append_right _ mem))
        fun r mem => off' r (List.mem_append_right _ mem)
      rcases Finset.mem_insert.mp mem' with rfl | old
      · exact ⟨mem, h, a, chain⟩
      · exact index.dirty y old
    · exact bytes r (BestStore.rest_coins mem)
    · exact fun x hit out => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x
        hit (outside_iff.mpr fun u at_ other => by
          rcases List.mem_cons.mp at_ with rfl | at_
          · exact outside_iff.mp out _ (.head _) (args' x other)
          · obtain rfl := List.mem_singleton.mp at_
            exact a₁.1 r (.tail _ (.tail _ mem)) x other hit)
  · refine away_cons (fun x hit other => (both.able r mem x hit).2.2 (inHash x other)) (away_cons
      (fun x hit other => (both.able r mem x hit).2.2 (own x (by
        rwa [arg] at other))) (away_cons ?_ away_nil))
    rw [arg]
    exact both.away r mem _ (.tail _ (.head _))
  · exact far' r mem u (BestStore.marks_sub at_)

end BtcLean.Impl.ISA.RV64.Chain
