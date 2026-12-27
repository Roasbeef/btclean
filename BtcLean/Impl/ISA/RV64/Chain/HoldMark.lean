import BtcLean.Impl.ISA.RV64.Chain.BestFlush
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # The status of a block in a reorganization

  Checked claims:
  * `HoldRun.mark`: `SetStatusFlags` changes the status of a node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop}

/-- `SetStatusFlags` changes the status of the node `x` and adds it to the set. -/
theorem HoldRun.mark {x b : Word} {h : BlockHeader} {a : List BlockHeader}
    (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (arg : q 10 = H.i) (node : q 11 = x) (flag : q 12 = b)
    (mem : (x + 112#64, 1) ∈ s.status) (chain : ChainAt G S x (h :: a))
    (link : (q 1).toNat % 2 = 0) (cheap : V.total s.dirty.card ≤ e)
    (next : ∀ hs W' q' heap, W' = withFlag W x b →
      HoldRun G V C S H f n { s with marks := hs, dirty := insert x s.dirty } t l W' c depth
        (e - V.total s.dirty.card) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexSetStatusBase, q, m⟩ post := by
  obtain ⟨⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, index⟩, held⟩ := run
  have run : HoldState G V S H f n s t l W depth e q m :=
    ⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, index⟩
  obtain ⟨one', two', three', far'⟩ := run.fixed args
  have a₁ := List.pairwise_cons.mp apart
  have a₂ := List.pairwise_cons.mp a₁.2
  have a₃ := List.pairwise_cons.mp a₂.2
  have first : Apart (H.i + 24#64, 24) (H.i + 56#64, 8) := a₁.1 _ (.head _)
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := a₁.1 _ (.tail _ (.head _))
  have third : Apart (H.i + 56#64, 8) (H.v, 32) := a₂.1 _ (.head _)
  have object := site.object
  have marks := pool.sub fun _ => BestStore.marks_sub
  have others := pool.sub fun _ => BestStore.rest_sub
  have free := index.free
  have lock := index.lock
  have one : (x + 112#64, 1) ∈ s.rest := BestStore.rest_status mem
  have self {v : List (Word × Nat)} : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ v) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have sub : Covered [(H.sp + 8#64, 24), (q 10 + 24#64, 24)] (holdRanges H.i H.v f) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    · obtain ⟨w, at_, part⟩ := args _ (.head _)
      exact ⟨w, .tail _ (.tail _ (.tail _ at_)), .trans (by region) part⟩
    · exact ⟨_, .head _, by rw [arg]; exact .refl⟩
  subst node flag
  refine leads_writeStatus lib now marks others index.near locks code one (index.alone mem)
    (d := readLE m (H.i + 56#64) 8) (by rw [arg]) index.marks (by rw [arg]; exact lock)
    (by region) (by rw [arg]; region) (by rw [arg]; region) (index.bytes _ mem) .refl link top
    thread (by omega) sub self (by
      rw [arg]
      exact List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩)
    (by rw [arg]; region) cheap
    fun q' heap top' thread' _ now still spares ⟨others, bytes, byte, lock, hs, ⟨own, far, new⟩,
      marks⟩ frozen => ?_
  rw [arg] at spares lock
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept)
      (away : Away r [holdArgs H.sp, (H.i + 24#64, 24)]) : Same r m heap :=
    fun x hit => spares r mem x hit (outside_iff.mpr fun u one other => by
      rcases List.mem_cons.mp one with rfl | one
      · exact away _ (.head _) x hit ((show Part (H.sp + 8#64, 24) (holdArgs H.sp) by region) x
          other)
      · obtain rfl := List.mem_singleton.mp one
        exact away _ (.tail _ (.head _)) x hit other)
  have set : readLE heap (H.i + 56#64) 8 = readLE m (H.i + 56#64) 8 :=
    (same (.tail _ (.head _)) (by region)).read .refl
  have view : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _))) (by region)
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have self' : Hits (q 11 + 112#64, 1) (q 11 + 112#64) := by
    simp only [Hits, BitVec.sub_self]
    decide
  have other {r : Word × Nat} (apart : Apart r (q 11 + 112#64, 1)) :
      r ≠ (q 11 + 112#64, 1) := by
    rintro rfl
    exact apart _ self' self'
  have coin (r : Word × Nat) (mem' : r ∈ s.coins) : Same r m heap :=
    bytes r (BestStore.rest_coins mem')
      (other (index.apart₁ _ mem r (List.mem_append_right _ mem')).symm)
  refine next hs _ q' heap rfl ⟨⟨now, ?_, ?_, site, off, apart, clear,
    same_all quiet fun r mem => ?_, top', thread', ?_⟩, coins.same held coin⟩
    (fun r mem => ?_) frozen
  · exact (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_remark.mp mem)
  · intro r mem
    rcases BestStore.mem_remark.mp mem with mem | mem
    · exact (new r mem).trace fun o one => fresh o (BestStore.marks_sub one)
    · exact (fresh r (BestStore.rest_sub mem)).last (others.held r mem)
  · exact same (List.mem_append_right _ mem) (away_cons (far' r mem _ (.head _)) (away_cons
      (clear r mem _ (.head _)) away_nil))
  · refine index.remark lock ((view.read (by region)).trans free) (fun x hit => view x (part x hit))
      (bytes _ (.head _) ?_) (by rw [set]; exact marks) (fun y mem' => ?_) (fun y mem' => ?_) far
        fun r mem => ?_
    · exact other (index.apart _ (List.mem_append_left _ mem))
    · rcases Finset.mem_insert.mp mem' with rfl | old
      · exact ⟨mem, h, a, chain⟩
      · exact index.dirty y old
    · by_cases eq : y = q 11
      · subst eq
        rw [withFlag, byte, index.status _ mem, Function.update_self]
      · rw [withFlag, Function.update_of_ne eq]
        refine ((bytes _ (BestStore.rest_status mem') fun same => eq ?_).read .refl).trans
          (index.status y mem')
        exact add_right_cancel (congrArg Prod.fst same)
    · exact (new r mem).off now.first fun o one => index.off o (BestStore.marks_sub one)
  · exact fun x hit away => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x
      hit (outside_iff.mpr fun u one other => by
        rcases List.mem_cons.mp one with rfl | one
        · exact outside_iff.mp away _ (.head _)
            ((show Part (H.sp + 8#64, 24) (holdArgs H.sp) by region) x other)
        · obtain rfl := List.mem_singleton.mp one
          exact a₁.1 r (.tail _ (.tail _ mem)) x other hit)

end BtcLean.Impl.ISA.RV64.Chain
