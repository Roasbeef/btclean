import BtcLean.Impl.ISA.RV64.Chain.BestFlush
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # btcd saves the block index behind a reorganization

  Checked claims:
  * `HoldState.flush`: `flushToDB` saves the changed nodes and empties their set. The state of
    the coins does not matter.
  * `HoldRun.flush`: the coins stay.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop}

/-- `flushToDB` saves the changed nodes and empties their set. -/
theorem HoldState.flush (run : HoldState G V S H f n s t l W depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (db : Database G V S H.i g) (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (arg : q 10 = H.i) (link : (q 1).toNat % 2 = 0) (cheap : 3 * G.fee ≤ e)
    (next : ∀ hs q' heap, (q' 10 = 0#64 ∧ ∀ r ∈ s.coins, Same r m heap) →
      HoldState G V S H f n { s with marks := hs, dirty := ∅ } t l W depth (e - 3 * G.fee) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexFlushBase, q, m⟩ post := by
  obtain ⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, index⟩ := id run
  obtain ⟨one', two', three', far'⟩ := run.fixed args
  have a₁ := List.pairwise_cons.mp apart
  have a₂ := List.pairwise_cons.mp a₁.2
  have a₃ := List.pairwise_cons.mp a₂.2
  have first : Apart (H.i + 24#64, 24) (H.i + 56#64, 8) := a₁.1 _ (.head _)
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := a₁.1 _ (.tail _ (.head _))
  have third : Apart (H.i + 56#64, 8) (H.v, 32) := a₂.1 _ (.head _)
  have object := site.object
  have still := now.world.still
  have last : ∀ r ∈ s.status, Lasting G m r := fun r mem =>
    (index.off r (BestStore.rest_sub (BestStore.rest_status mem))).lasting
      (pool.held r (BestStore.rest_sub (BestStore.rest_status mem)))
  have more : Extends S (S.keep m s.status) := extends_keep still
  have marks := pool.sub fun _ => BestStore.marks_sub
  have others := pool.sub fun _ => BestStore.rest_sub
  have free := index.free
  have lock := index.lock
  have self {v : List (Word × Nat)} : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ v) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have sub : Covered [(H.sp + 8#64, 8), (H.i + 24#64, 24), (H.i + 56#64, 8)]
      (holdRanges H.i H.v f) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩⟩
    obtain ⟨w, at_, part⟩ := args _ (.head _)
    exact ⟨w, .tail _ (.tail _ (.tail _ at_)), .trans (by region) part⟩
  have use : Covered [(H.sp + 8#64, 8), (H.i + 24#64, 24), (H.i + 56#64, 8)]
      (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨w, at_, part⟩ := sub r mem
    exact ⟨w, List.mem_append_left _ at_, part⟩
  replace sub : Covered [(q 2 + 8#64, 8), (q 10 + 24#64, 24), (q 10 + 56#64, 8)]
      (holdRanges H.i H.v f) := by
    rw [top, arg]
    exact sub
  replace use : Covered [(q 2 + 8#64, 8), (q 10 + 24#64, 24), (q 10 + 56#64, 8)]
      (holdRanges H.i H.v f ++ H.kept) := by
    rw [top, arg]
    exact use
  have ready := now.ready_pool (qs := []) (d := G.deep + 48 + 152) (cost := 3 * G.fee) marks .refl
    link top thread sub use (fun _ mem => nomatch mem) (by omega) cheap (by
      rw [top, arg]
      go_separate)
  have call := leads_indexFlush rt lib (more.database (arg ▸ db)) (more.constant type) jumps locks
    code (ready.keep last fun r mem r' one => ?_) (fun r mem => ?_) (by rw [top]; region)
      (by rw [arg]; region) (by rw [arg]; region) (arg ▸ lock) rfl (arg ▸ index.marks)
        fun x mem => ?_
  · refine leads_renew now marks others index.near call .refl top thread sub use self cheap
      fun q' heap top' thread' _ now still spares ⟨renew, others, bytes, result⟩ frozen => ?_
    obtain ⟨lock, hs, K, marks, new, ends⟩ := result
    obtain ⟨own, far, new⟩ := renew hs new
    obtain ⟨zero, rfl⟩ : q' 10 = 0#64 ∧ K = ∅ := ends.resolve_right fun h => works h.2.2.1
    rw [top, arg] at spares
    rw [arg] at lock marks
    have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept)
        (away : Away r [holdArgs H.sp, (H.i + 24#64, 24), (H.i + 56#64, 8)]) : Same r m heap :=
      fun x hit => spares r mem x hit (outside_iff.mpr fun u one other => by
        rcases List.mem_cons.mp one with rfl | one
        · exact away _ (.head _) x hit ((show Part (H.sp + 8#64, 8) (holdArgs H.sp) by region) x
            other)
        · exact away _ (.tail _ one) x hit other)
    have view : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _))) (by region)
    have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
    refine next hs q' heap ⟨zero, fun r mem => bytes r (BestStore.rest_coins mem)⟩ ⟨now, ?_, ?_,
      site, off, apart, clear, same_all quiet fun r mem => ?_, top', thread', ?_⟩
        (fun r mem => ?_) frozen
    · exact (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_remark.mp mem)
    · intro r mem
      rcases BestStore.mem_remark.mp mem with mem | mem
      · exact (new r mem).trace fun o one => fresh o (BestStore.marks_sub one)
      · exact (fresh r (BestStore.rest_sub mem)).last (others.held r mem)
    · exact same (List.mem_append_right _ mem) (away_cons (far' r mem _ (.head _)) (away_cons
        (clear r mem _ (.head _)) (away_cons (clear r mem _ (.tail _ (.head _))) away_nil)))
    · refine index.remark lock ((view.read (by region)).trans free)
        (fun x hit => view x (part x hit))
        (bytes _ (.head _)) marks (fun x mem => nomatch mem) (fun x mem => ?_) far fun r mem => ?_
      · exact ((bytes _ (BestStore.rest_status mem)).read .refl).trans (index.status x mem)
      · exact (new r mem).off now.first fun o one => index.off o (BestStore.marks_sub one)
    · exact fun x hit away => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x
        hit (outside_iff.mpr fun u one other => by
          rcases List.mem_cons.mp one with rfl | one
          · exact outside_iff.mp away _ (.head _)
              ((show Part (H.sp + 8#64, 8) (holdArgs H.sp) by region) x other)
          · rcases List.mem_cons.mp one with rfl | one
            · exact a₁.1 r (.tail _ (.tail _ mem)) x other hit
            · obtain rfl := List.mem_singleton.mp one
              exact a₂.1 r (.tail _ mem) x other hit)
  · obtain ⟨r'', two, part⟩ := use r mem
    exact fun x hit other => pool.away r' (BestStore.rest_sub (BestStore.rest_status one)) r'' two x
      other (part x hit)
  · exact (marks.able r mem).keep fun r' one =>
      index.near r mem r' (BestStore.rest_status one)
  · obtain ⟨mem, h, l, chain⟩ := index.dirty x mem
    exact ⟨keep_within mem, h, l, more.chain chain⟩

/-- `flushToDB` saves the changed nodes and empties their set. The coins stay. -/
theorem HoldRun.flush (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (db : Database G V S H.i g)
    (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (arg : q 10 = H.i) (link : (q 1).toNat % 2 = 0) (cheap : 3 * G.fee ≤ e)
    (next : ∀ hs q' heap, q' 10 = 0#64 →
      HoldRun G V C S H f n { s with marks := hs, dirty := ∅ } t l W c depth (e - 3 * G.fee) q'
        heap →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexFlushBase, q, m⟩ post :=
  run.toHoldState.flush rt lib db works type jumps locks code args spill deep arg link cheap
    fun hs q' heap ⟨zero, same⟩ state spares frozen =>
      next hs q' heap zero ⟨state, coins.same run.coins same⟩ spares frozen

end BtcLean.Impl.ISA.RV64.Chain
