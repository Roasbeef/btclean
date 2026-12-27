import BtcLean.Impl.ISA.RV64.Chain.AcceptCalls
import BtcLean.Impl.ISA.RV64.Chain.BestCoins
import BtcLean.Impl.ISA.RV64.Chain.BtcdStatusCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun

/-!
  # Calls of connectBestChain that change the block index

  Checked claims:
  * `BestState.flush`: `flushToDB` saves the changed nodes. The status bytes are inputs
    for this call.
  * `BestState.mark`: `SetStatusFlags` changes the status of a node.
  * `BestRun.flush`, `BestRun.mark`: the same with the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {S : Given} {A : Activation} {old : List (Word × Nat)}
  {u q : Nat → Word} {i v t g : Word} {s : BestStore} {l : List BlockHeader}
  {W : Word → Word} {depth e : Nat} {m : Memory} {post : State → Prop} {C : CoinView}
  {c : CoinState}

/-- The status of the block at `x` gets the bits `b`. -/
abbrev withFlag (W : Word → Word) (x b : Word) : Word → Word :=
  Function.update W x ((W x ||| b) &&& 0xff#64)

/-- `flushToDB` saves the changed nodes and empties their set. -/
theorem BestState.flush (run : BestState G V S A old u i v s t l W depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (db : Database G V S i g) (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth) (arg : q 10 = i)
    (link : (q 1).toNat % 2 = 0) (cheap : 3 * G.fee ≤ e)
    (next : ∀ q' heap hs, q' 10 = 0#64 →
      BestState G V S A old u i v { s with marks := hs, dirty := ∅ } t l W depth (e - 3 * G.fee)
        q' heap → (∀ r ∈ s.coins, Same r m heap) →
      Same (u 2 + 18446744073709551384#64, 232) m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexFlushBase, q, m⟩ post := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩, index⟩ := run
  obtain ⟨link', thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := id rest
  have object := site.object
  delta bestRanges at now pool away
  have still := now.world.still
  have last : ∀ r ∈ s.status, Lasting G m r := fun r mem =>
    (index.off r (BestStore.rest_sub (BestStore.rest_status mem))).lasting
      (pool.held r (BestStore.rest_sub (BestStore.rest_status mem)))
  have more : Extends S (S.keep m s.status) := extends_keep still
  have marks := pool.sub fun _ => BestStore.marks_sub
  have others := pool.sub fun _ => BestStore.rest_sub
  have free := index.free
  have lock := index.lock
  subst arg
  have sub : Covered [(q 2 + 8#64, 8), (q 10 + 24#64, 24), (q 10 + 56#64, 8)]
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u (q 10) v) := by rw [top]; region
  have ready := now.ready_pool (qs := []) (d := G.deep + 48 + 152) (cost := 3 * G.fee) marks .refl
    link top thread sub sub (fun _ mem => nomatch mem) (by omega) cheap (by rw [top]; go_separate)
  have call := leads_indexFlush rt lib (more.database db) (more.constant type) jumps locks code
    (ready.keep last fun r mem r' one => ?_) (fun r mem => ?_) (by rw [top]; region) (by region)
    (by region) lock rfl index.marks fun x mem => ?_
  · refine leads_renew now marks others index.near call .refl top thread sub sub
      (fun r mem => ⟨r, mem, .refl⟩) cheap
      fun q' heap top' thread' _ now still spares ⟨renew, others, bytes, result⟩ frozen => ?_
    obtain ⟨lock, hs, K, marks, new, ends⟩ := result
    obtain ⟨own, far, new⟩ := renew hs new
    obtain ⟨zero, rfl⟩ : q' 10 = 0#64 ∧ K = ∅ := ends.resolve_right fun h => works h.2.2.1
    rw [top] at spares
    refine next q' heap hs zero ⟨now, ?_, ?_, rest, top', thread', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      (fun r mem => bytes r (BestStore.rest_coins mem)) ?_ frozen
    · exact (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_remark.mp mem)
    · intro r mem
      rcases BestStore.mem_remark.mp mem with mem | mem
      · exact (new r mem).trace fun o one => fresh o (BestStore.marks_sub one)
      · exact (fresh r (BestStore.rest_sub mem)).last (others.held r mem)
    case refine_9 =>
      refine index.remark lock ?_ ?_ (bytes _ (.head _)) marks (fun x mem => nomatch mem)
        (fun x mem => ?_) far fun r mem => ?_
      · simp only [readMemory]
      · region
      · exact ((bytes _ (BestStore.rest_status mem)).read .refl).trans (index.status x mem)
      · exact (new r mem).off now.first fun o one => index.off o (BestStore.marks_sub one)
    all_goals first | region | simp only [readMemory]
  · obtain ⟨r'', two, part⟩ := sub r mem
    exact fun x hit other => pool.away r' (BestStore.rest_sub (BestStore.rest_status one)) r'' two x
      other (part x hit)
  · exact (marks.able r mem).keep fun r' one =>
      index.near r mem r' (BestStore.rest_status one)
  · obtain ⟨mem, h, l, chain⟩ := index.dirty x mem
    exact ⟨keep_within mem, h, l, more.chain chain⟩

/-- `SetStatusFlags` changes the status of the node `x` and adds it to the set. -/
theorem BestState.mark {x b : Word} {h : BlockHeader} {a : List BlockHeader}
    (run : BestState G V S A old u i v s t l W depth e q m) (lib : IndexLibrary G V)
    (locks : Linked G.p BtcdLockRV64.image m) (code : Linked G.p BtcdIndexRV64.image m)
    (deep : G.deep + 512 ≤ depth) (arg : q 10 = i) (node : q 11 = x) (flag : q 12 = b)
    (mem : (x + 112#64, 1) ∈ s.status) (chain : ChainAt G S x (h :: a))
    (link : (q 1).toNat % 2 = 0) (cheap : V.total s.dirty.card ≤ e)
    (next : ∀ q' heap hs,
      BestState G V S A old u i v { s with marks := hs, dirty := insert x s.dirty } t l
        (withFlag W x b) depth (e - V.total s.dirty.card) q'
        heap → (∀ r ∈ s.coins, Same r m heap) →
      Same (u 2 + 18446744073709551384#64, 232) m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexSetStatusBase, q, m⟩ post := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩, index⟩ := run
  obtain ⟨link', thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := id rest
  have object := site.object
  delta bestRanges at now pool away
  have still := now.world.still
  have marks := pool.sub fun _ => BestStore.marks_sub
  have others := pool.sub fun _ => BestStore.rest_sub
  have free := index.free
  have lock := index.lock
  have one : (x + 112#64, 1) ∈ s.rest := BestStore.rest_status mem
  subst arg node flag
  refine leads_writeStatus lib now marks others index.near locks code one (index.alone mem) rfl
    index.marks lock (by region) (by region) (by region) (index.bytes _ mem) .refl link
    top thread (by omega) (by region) (fun r mem => ⟨r, mem, .refl⟩) (by region)
    (by region) cheap
    fun q' heap top' thread' _ now still spares ⟨others, bytes, byte, lock, hs, ⟨own, far, new⟩,
      marks⟩ frozen => ?_
  have set : readLE heap (q 10 + 56#64) 8 = readLE m (q 10 + 56#64) 8 := by
    simp only [readMemory]
  have self : Hits (q 11 + 112#64, 1) (q 11 + 112#64) := by
    simp only [Hits, BitVec.sub_self]
    decide
  have other {r : Word × Nat} (apart : Apart r (q 11 + 112#64, 1)) :
      r ≠ (q 11 + 112#64, 1) := by
    rintro rfl
    exact apart _ self self
  refine next q' heap hs ⟨now, ?_, ?_, rest, top', thread', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    (fun r mem' => bytes r (BestStore.rest_coins mem') ?_) ?_ frozen
  · exact (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_remark.mp mem)
  · intro r mem
    rcases BestStore.mem_remark.mp mem with mem | mem
    · exact (new r mem).trace fun o one => fresh o (BestStore.marks_sub one)
    · exact (fresh r (BestStore.rest_sub mem)).last (others.held r mem)
  case refine_9 =>
    refine index.remark lock ?_ ?_ (bytes _ (.head _) ?_) (by rw [set]; exact marks)
      (fun y mem' => ?_) (fun y mem' => ?_) far fun r mem => ?_
    · simp only [readMemory]
    · region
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
  case refine_10 =>
    exact other (index.apart₁ _ mem r (List.mem_append_right _ mem')).symm
  all_goals first | region | simp only [readMemory]

/-- `flushToDB` does not change the coins. -/
theorem BestRun.flush (run : BestRun G V C S A old u i v s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10)) (db : Database G V S i g)
    (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth) (arg : q 10 = i)
    (link : (q 1).toNat % 2 = 0) (cheap : 3 * G.fee ≤ e)
    (next : BestTurns G V C S A old u i v t l W depth (e - 3 * G.fee) m (q 1)
      (fun s' c' q' _ => q' 10 = 0#64 ∧ c' = c ∧ ∃ hs, s' = { s with marks := hs, dirty := ∅ })
      post) : Leads G.p G.lib ⟨btcdRV64IndexFlushBase, q, m⟩ post :=
  run.toBestState.flush rt lib db works type jumps locks code deep arg link cheap
    fun q' heap hs zero state bytes same frozen =>
      next _ c q' heap ⟨zero, rfl, hs, rfl⟩ ⟨state, coins.same run.coins bytes⟩ same frozen

/-- `SetStatusFlags` does not change the coins. -/
theorem BestRun.mark {x b : Word} {h : BlockHeader} {a : List BlockHeader}
    (run : BestRun G V C S A old u i v s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth) (arg : q 10 = i)
    (node : q 11 = x) (flag : q 12 = b) (mem : (x + 112#64, 1) ∈ s.status)
    (chain : ChainAt G S x (h :: a))
    (link : (q 1).toNat % 2 = 0) (cheap : V.total s.dirty.card ≤ e)
    (next : BestTurns G V C S A old u i v t l
      (withFlag W x b) depth
      (e - V.total s.dirty.card) m (q 1) (fun s' c' _ _ => c' = c ∧ ∃ hs,
        s' = { s with marks := hs, dirty := insert x s.dirty }) post) :
    Leads G.p G.lib ⟨btcdRV64IndexSetStatusBase, q, m⟩ post :=
  run.toBestState.mark lib locks code deep arg node flag mem chain link cheap
    fun q' heap hs state bytes same frozen =>
      next _ c q' heap ⟨rfl, hs, rfl⟩ ⟨state, coins.same run.coins bytes⟩ same frozen

end BtcLean.Impl.ISA.RV64.Chain
