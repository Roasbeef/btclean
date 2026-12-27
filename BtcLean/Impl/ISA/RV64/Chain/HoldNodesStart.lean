import BtcLean.Impl.ISA.RV64.Chain.BtcdNodes
import BtcLean.Impl.ISA.RV64.Chain.HoldMove

/-!
  # btcd's connectBestChain calls getReorganizeNodes

  Checked claims:
  * `HoldState.nodesStart`: a function that holds the best chain can call `getReorganizeNodes`.
  * `HoldState.nodesApart`: a range that meets neither the storage of the index nor the one of
    the view meets no range that this call writes.
  * `HoldState.nodesSpares`: the call leaves everything else of the function alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {depth e k : Nat} {q : Nat → Word} {m : Memory}

/-- The ranges that getReorganizeNodes reads or changes besides the set of changed nodes. -/
def nodeRanges (v : Word) (s : BestStore) : List (Word × Nat) :=
  (v + 8#64, 24) :: (s.array, 8 * s.room) :: s.status

/-- A range that meets none of these meets no range that the call writes. -/
theorem HoldState.nodesApart {u r : Word × Nat}
    (mem : u ∈ [(H.sp + 8#64, 16), (H.i + 24#64, 24), (H.v, 4)] ++
      (nodeRanges H.v s ++ s.marks))
    (one : Apart (holdArgs H.sp) r) (two : Apart (H.i + 24#64, 24) r) (three : Apart (H.v, 32) r)
    (four : ∀ u ∈ s.others, Apart u r) : Apart u r := by
  simp only [nodeRanges, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | mem | mem
  · exact fun x hit => one x ((show Part (H.sp + 8#64, 16) (holdArgs H.sp) by region) x hit)
  · exact two
  · exact fun x hit => three x ((show Part (H.v, 4) (H.v, 32) by region) x hit)
  · exact fun x hit => three x ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit)
  · exact four _ (.head _)
  · exact four u (.tail _ (List.mem_append_left _ mem))
  · exact four u (.tail _ (List.mem_append_right _ mem))

/-- The conditions of the call. -/
theorem HoldState.nodesStart (run : HoldState G V S H f n s t l W depth e q m)
    (args : Covered [holdArgs H.sp] f) (deep : G.deep + 512 ≤ depth)
    (link : (q 1).toNat % 2 = 0) (cheap : k ≤ e) :
    Ready G S q m [(q 2 + 8#64, 16), (H.i + 24#64, 24), (H.v, 4)]
      ([(H.i + 56#64, 8)] ++ (nodeRanges H.v s ++ s.marks)) (G.deep + 88 + 88) k ∧
    Now G S H.entry H.sp depth (holdRanges H.i H.v f ++ s.ranges)
      (holdRanges H.i H.v f ++ H.kept ++ s.ranges) n e m ∧
    Covered ([(q 2 + 8#64, 16), (H.i + 24#64, 24), (H.v, 4)] ++ (nodeRanges H.v s ++ s.marks))
      (holdRanges H.i H.v f ++ s.ranges) ∧
    (∀ r ∈ nodeRanges H.v s ++ s.marks, Able G S r) ∧
    (∀ r ∈ nodeRanges H.v s ++ s.marks, Away r [(H.i + 56#64, 8)]) ∧
    (∀ r ∈ nodeRanges H.v s, ∀ r' ∈ nodeRanges H.v s, r ≠ r' → Apart r r') ∧
    (∀ r ∈ nodeRanges H.v s, Owned G.p.readable G.p.writable 1 r) ∧
    (∀ r ∈ s.marks, Away r (nodeRanges H.v s)) ∧
    ∀ r ∈ [(H.v + 8#64, 24), (s.array, 8 * s.room)], r ∈ nodeRanges H.v s ∧ Lasting G m r := by
  obtain ⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, held⟩ := id run
  obtain ⟨one', two', three', far'⟩ := run.fixed args
  have a₁ := List.pairwise_cons.mp apart
  have a₂ := List.pairwise_cons.mp a₁.2
  have a₃ := List.pairwise_cons.mp a₂.2
  have first : Apart (H.i + 24#64, 24) (H.i + 56#64, 8) := a₁.1 _ (.head _)
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := a₁.1 _ (.tail _ (.head _))
  have third : Apart (H.i + 56#64, 8) (H.v, 32) := a₂.1 _ (.head _)
  have object := site.object
  have object' := site.object'
  obtain ⟨w, at_, part⟩ := args _ (.head _)
  have front {r : Word × Nat} (mem : r ∈ s.ranges) (u : Word × Nat)
      (one : u ∈ holdRanges H.i H.v f) : Apart r u := pool.away r mem u (List.mem_append_left _ one)
  have view : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have free : Part (H.v, 4) (H.v, 32) := by region
  have cases {r : Word × Nat} (mem : r ∈ nodeRanges H.v s) :
      r = (H.v + 8#64, 24) ∨ r = (s.array, 8 * s.room) ∨ r ∈ s.status := by
    simpa only [nodeRanges, List.mem_cons] using mem
  have mine {r : Word × Nat} (mem : r ∈ nodeRanges H.v s ++ s.marks) :
      r = (H.v + 8#64, 24) ∨ r ∈ s.ranges :=
    (List.mem_append.mp mem).elim (fun mem => (cases mem).imp_right fun one =>
      one.elim (fun eq => eq ▸ .head _) BestStore.status_sub) fun mem => .inr
        (BestStore.marks_sub mem)
  have cover : ∀ r ∈ nodeRanges H.v s ++ s.marks,
      ∃ u ∈ holdRanges H.i H.v f ++ s.ranges, Part r u :=
    fun r mem => (mine mem).elim (fun eq => ⟨_, .tail _ (.tail _ (.head _)), eq ▸ view⟩)
      fun mem => ⟨r, List.mem_append_right _ mem, .refl⟩
  have both := now.with_pool pool
  have low : Part (q 2 + 8#64, 16) (holdArgs H.sp) := by rw [top]; region
  have near {r : Word × Nat} (mem : r ∈ (H.i + 24#64, 24) :: (H.i + 56#64, 8) :: (H.v, 32) ::
      s.ranges) : Apart (q 2 + 8#64, 16) r := fun x hit other => by
    have inside := low x hit
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | mem
    · exact one' _ (.head _) x other inside
    · exact two' _ (.head _) x other inside
    · exact three' _ (.head _) x other inside
    · exact front mem w (.tail _ (.tail _ (.tail _ at_))) x other (part x inside)
  have beside {u r : Word × Nat} (one : u ∈ holdRanges H.i H.v f) (apart : Apart u (H.v + 8#64, 24))
      (mem : r ∈ nodeRanges H.v s ++ s.marks) : Apart u r := by
    rcases mine mem with rfl | mem
    · exact apart
    · exact (front mem u one).symm
  have sub : Covered [(q 2 + 8#64, 16), (H.i + 24#64, 24), (H.v, 4)] (holdRanges H.i H.v f) :=
    List.forall_mem_cons.mpr ⟨⟨w, .tail _ (.tail _ (.tail _ at_)), low.trans part⟩,
      List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr
        ⟨_, .tail _ (.tail _ (.head _)), free⟩⟩⟩
  have wide {v : List (Word × Nat)} (sub : Covered v (holdRanges H.i H.v f)) :
      Covered (v ++ (nodeRanges H.v s ++ s.marks)) (holdRanges H.i H.v f ++ s.ranges) :=
    fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨u, one, part⟩ := sub r mem
      exact ⟨u, List.mem_append_left _ one, part⟩
    · exact cover r mem
  have more {v : List (Word × Nat)} (sub : Covered v (holdRanges H.i H.v f ++ s.ranges)) :
      Covered v (holdRanges H.i H.v f ++ H.kept ++ s.ranges) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    refine ⟨u, List.mem_append.mpr ((List.mem_append.mp one).imp_left (List.mem_append_left _)),
      part⟩
  have off' : ∀ r ∈ s.marks, Away r (nodeRanges H.v s) := fun r mem u one => by
    rcases cases one with rfl | one
    · exact (front (BestStore.marks_sub mem) _ (.tail _ (.tail _ (.head _)))).mono_right view
    · exact held.near r mem u (one.elim (fun eq => eq ▸ .head _) BestStore.rest_status)
  refine ⟨?_, both, wide sub, fun r mem => ?_, fun r mem => ?_, fun r mem r' mem' ne => ?_,
    fun r mem => ?_, off', fun r mem => ?_⟩
  · refine both.ready .refl link top thread (fun r mem => wide sub r (List.mem_append_left _ mem))
      (fun r mem => more (wide sub) r (List.mem_append_left _ mem)) (more (wide
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))) (by omega) cheap
          ⟨fun r mem => ?_, fun r mem => ?_, fun r mem => ?_, trivial⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at mem
      rcases mem with rfl | rfl | rfl | mem
      · exact near (.head _)
      · exact (near (.tail _ (.tail _ (.head _)))).mono_right free
      · exact near (.tail _ (.head _))
      · rcases mine mem with rfl | mem
        · exact (near (.tail _ (.tail _ (.head _)))).mono_right view
        · exact near (.tail _ (.tail _ (.tail _ mem)))
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · exact second.mono_right free
      · exact first
      · exact beside (.head _) (second.mono_right view) mem
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact (third.mono_right free).symm
      · rcases mine mem with rfl | mem
        · region
        · exact ((front mem _ (.tail _ (.tail _ (.head _)))).mono_right free).symm
  · obtain ⟨u, one, part⟩ := cover r mem
    exact (both.able u one).part part
  · exact List.forall_mem_singleton.mpr
      (beside (.tail _ (.head _)) (third.mono_right view) mem).symm
  · rcases cases mem with rfl | rfl | mem <;> rcases cases mem' with rfl | rfl | mem'
    · exact absurd rfl ne
    · exact ((front (.head _) _ (.tail _ (.tail _ (.head _)))).mono_right view).symm
    · exact ((front (BestStore.status_sub mem') _ (.tail _ (.tail _ (.head _)))).mono_right
        view).symm
    · exact (front (.head _) _ (.tail _ (.tail _ (.head _)))).mono_right view
    · exact absurd rfl ne
    · exact held.apart r' (List.mem_append_left _ mem')
    · exact (front (BestStore.status_sub mem) _ (.tail _ (.tail _ (.head _)))).mono_right view
    · exact (held.apart r (List.mem_append_left _ mem)).symm
    · exact held.single r mem r' mem' ne
  · rcases cases mem with rfl | rfl | mem
    · region
    · exact owned_prefix held.array le_rfl rfl
    · exact held.bytes r mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨.head _, (off.part view).lasting ((both.held _ (List.mem_append_left _
        (List.mem_append_left _ (.tail _ (.tail _ (.head _)))))).part view)⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨.tail _ (.head _), (held.off _ (.head _)).lasting (pool.held _ (.head _))⟩

/-- The call leaves the pointer to the set, the ranges that the function only reads, the coins
and the frame of the function alone. -/
theorem HoldState.nodesSpares {heap : Memory} (run : HoldState G V S H f n s t l W depth e q m)
    (args : Covered [holdArgs H.sp] f)
    (spares : Spares (holdRanges H.i H.v f ++ H.kept ++ s.ranges)
      ([(H.sp + 8#64, 16), (H.i + 24#64, 24), (H.v, 4)] ++ (nodeRanges H.v s ++ s.marks)) m heap) :
    Same (H.i + 56#64, 8) m heap ∧ (∀ r ∈ H.kept, Same r m heap) ∧
      (∀ r ∈ s.coins, Same r m heap) ∧ Spares f [holdArgs H.sp] m heap := by
  obtain ⟨one', two', three', far'⟩ := run.fixed args
  have a₁ := List.pairwise_cons.mp run.apart
  have a₂ := List.pairwise_cons.mp a₁.2
  have a₃ := List.pairwise_cons.mp a₂.2
  have at_ {r : Word × Nat} (mem : r ∈ s.ranges) (u : Word × Nat)
      (one : u ∈ holdRanges H.i H.v f) : Apart u r :=
    (run.pool.away r mem u (List.mem_append_left _ one)).symm
  have spare {r : Word × Nat} (mem : r ∈ s.ranges) : Apart (holdArgs H.sp) r :=
    fun x hit other => by
      obtain ⟨w, one, part⟩ := args _ (.head _)
      exact at_ mem w (.tail _ (.tail _ (.tail _ one))) x (part x hit) other
  have outer {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept ++ s.ranges)
      (one : Apart (holdArgs H.sp) r) (two : Apart (H.i + 24#64, 24) r) (three : Apart (H.v, 32) r)
      (four : ∀ u ∈ s.others, Apart u r) : Same r m heap := fun x hit =>
    spares r mem x hit (outside_iff.mpr fun u at_ other =>
      nodesApart at_ one two three four x other hit)
  refine ⟨outer (List.mem_append_left _ (.tail _ (.head _))) (two' _ (.head _)).symm
    (a₁.1 _ (.head _)) (a₂.1 _ (.head _)).symm fun u one => (at_ (BestStore.others_sub one) _
      (.tail _ (.head _))).symm, fun r mem => ?_, fun r mem => ?_, fun r mem x hit off => ?_⟩
  · have away := run.clear r mem
    exact outer (List.mem_append_left _ (List.mem_append_right _ mem)) (far' r mem _ (.head _)).symm
      (away _ (.head _)).symm (away _ (.tail _ (.tail _ (.head _)))).symm fun u one =>
        run.pool.away u (BestStore.others_sub one) r (List.mem_append_right _ mem)
  · have one := BestStore.coins_sub mem
    exact outer (List.mem_append_right _ one) (spare one) (at_ one _ (.head _)) (at_ one _
      (.tail _ (.tail _ (.head _)))) fun u at_ => (run.index.far r mem u at_).symm
  · have part : Part (x, 1) r := fun z one => by
      have : z = x := by
        simp only [Hits] at one
        bv_omega
      exact this ▸ hit
    refine spares r (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _
      mem))))) x hit (outside_iff.mpr fun u one other => nodesApart (r := (x, 1)) one
        (fun z hit' same => outside_iff.mp off _ (.head _) ?_)
        ((a₁.1 r (.tail _ (.tail _ mem))).mono_right part) ((a₃.1 r mem).mono_right part)
          (fun u two => (run.pool.away u (BestStore.others_sub two) r (List.mem_append_left _
            (.tail _ (.tail _ (.tail _ mem))))).mono_right part) x other ?_)
    · have : z = x := by
        simp only [Hits] at same
        bv_omega
      exact this ▸ hit'
    · simp only [Hits, BitVec.sub_self]
      decide

end BtcLean.Impl.ISA.RV64.Chain
