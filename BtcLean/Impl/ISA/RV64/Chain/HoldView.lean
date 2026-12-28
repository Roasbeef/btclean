import BtcLean.Impl.ISA.RV64.Chain.Go.Inner
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # A new view in a reorganization

  The functions of a reorganization create an empty UtxoViewpoint. First they create an empty
  map, then they allocate the object. The map is a guest among the ranges that no call changes
  until the view belongs to the storage of the coins.

  Checked claims:
  * `HoldRun.small`: `makemap_small` returns an empty map.
  * `HoldRun.deposit`: the object and the map join the storage of the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges `hs` are new in the memory `b`. They meet no range of the storage, and no kept
range. The memory `b` still has the bytes of the kept ranges. -/
def Guests (G : Program) (S : Given) (H : HoldSite) (s : BestStore) (hs : List (Word × Nat))
    (b : Memory) : Prop :=
  (∀ r ∈ hs, Fresh G H.entry.mem b [] r ∧ Able G S r ∧ Away r (s.ranges ++ H.kept)) ∧
    ∀ r ∈ H.kept, Same r H.base b

/-- The function keeps the ranges `hs` as well. -/
abbrev HoldSite.hosting (H : HoldSite) (hs : List (Word × Nat)) (b : Memory) : HoldSite :=
  { H with kept := hs ++ H.kept, base := b }

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n hs : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e : Nat} {q : Nat → Word} {m b : Memory}
  {post : State → Prop} {r : Word × Nat}

/-- `makemap_small` returns an empty map. -/
theorem HoldRun.small (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (link : (q 1).toNat % 2 = 0) (deep : G.deep ≤ depth)
    (cheap : G.fee ≤ e)
    (next : ∀ hs q' heap, C.empty heap (q' 10) hs ∧ Guests G S H s hs heap →
      HoldRun G V C S (H.hosting hs heap) f n s t l W c depth (e - G.fee) q' heap →
      Spares f [] m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨0x7a970#64, q, m⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => (nomatch mem)
  refine leads_renew (rs := []) (hs := []) run.now .nil run.pool (fun _ mem => (nomatch mem))
    (coins.small S q m (run.now.ready .refl link run.top run.thread none none none deep cheap
      trivial)) .refl run.top run.thread none none
      (fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩) cheap
      fun q' heap top thread _ now _ spares ⟨renew, pool, bytes, hs, new, empty⟩ frozen => ?_
  obtain ⟨own, far, fresh⟩ := renew hs new
  have same (r : Word × Nat) (mem : r ∈ holdRanges H.i H.v f ++ H.kept) : Same r m heap :=
    fun x hit => spares r mem x hit (outside_iff.mpr fun _ mem => nomatch mem)
  have quiet (r : Word × Nat) (mem : r ∈ H.kept) : Same r m heap :=
    same r (List.mem_append_right _ mem)
  have next' := run.toHoldState.next lib now pool run.apart run.clear quiet bytes
    (run.index.lock.same (same _ (.head _))) (same _ (.tail _ (.head _)))
    (fun x hit => same _ (.tail _ (.tail _ (.head _))) x
      ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit))
    (((same _ (.tail _ (.tail _ (.head _)))).read (by region)).trans run.index.free) top thread
  refine next hs q' heap ⟨empty, fun r mem => ⟨fresh r mem, own.able r mem, fun u at_ =>
    (List.mem_append.mp at_).elim (far r mem u) fun at_ =>
      own.away r mem u (List.mem_append_right _ at_)⟩,
    same_all run.quiet quiet⟩ ⟨⟨{ now with held := fun r mem => ?_ }, { pool with away := ?_ },
      next'.fresh, run.site, run.off, run.apart, fun r mem => ?_, fun r _ _ _ => rfl, top, thread,
        next'.index⟩, coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
          (fun r mem => spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem)))) frozen
  · rcases List.mem_append.mp mem with mem | mem
    · exact now.held r (List.mem_append_left _ mem)
    · rcases List.mem_append.mp mem with mem | mem
      · exact own.held r mem
      · exact now.held r (List.mem_append_right _ mem)
  · intro r mem u at_
    rcases List.mem_append.mp at_ with at_ | at_
    · exact pool.away r mem u (List.mem_append_left _ at_)
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact (far u at_ r mem).symm
      · exact pool.away r mem u (List.mem_append_right _ at_)
  · rcases List.mem_append.mp mem with mem | mem
    · exact fun u at_ => own.away r mem u (List.mem_append_left _ at_)
    · exact run.clear r mem

/-- The object `r` and the map join the storage of the coins. -/
theorem HoldRun.deposit
    (run : HoldRun G V C S (H.hosting hs b) (r :: f) n s t l W c depth e q m)
    (guests : Guests G S H s hs b) (new : r ∈ n)
    (held : C.holds S m H.b (r :: (hs ++ s.coins)) c') :
    HoldRun G V C S H f n { s with coins := r :: (hs ++ s.coins) } t l W c' depth e q m := by
  obtain ⟨guest, old⟩ := guests
  have mine {u : Word × Nat} (mem : u ∈ hs) {x : Word} (hit : Hits u x) :
      ¬G.heap.live H.entry.mem x := fun live => by
    obtain ⟨_, bad, _⟩ := ((guest u mem).1 x hit).2.2.2 live
    cases bad
  have inner {u : Word × Nat} (mem : u ∈ holdRanges H.i H.v f) :
      u ∈ holdRanges H.i H.v (r :: f) := by
    rcases mem_ranges.mp mem with mem | mem
    · exact mem_ranges.mpr (.inl mem)
    · exact mem_ranges.mpr (.inr (.tail _ mem))
  have own : r ∈ holdRanges H.i H.v (r :: f) := mem_ranges.mpr (.inr (.head _))
  have wide {u : Word × Nat} (mem : u ∈ holdRanges H.i H.v f ++ H.kept) :
      u ∈ holdRanges H.i H.v (r :: f) ++ (hs ++ H.kept) :=
    (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (inner mem))
      fun mem => List.mem_append_right _ (List.mem_append_right _ mem)
  have hosted {u : Word × Nat} (mem : u ∈ hs) :
      u ∈ holdRanges H.i H.v (r :: f) ++ (hs ++ H.kept) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have order : (holdRanges H.i H.v f).Pairwise Apart ∧ Away r (holdRanges H.i H.v f) := by
    have p₁ := List.pairwise_cons.mp run.apart
    have p₂ := List.pairwise_cons.mp p₁.2
    have p₃ := List.pairwise_cons.mp p₂.2
    have p₄ := List.pairwise_cons.mp p₃.2
    refine ⟨run.apart.sublist (((List.sublist_cons_self _ _).cons_cons _).cons_cons _ |>.cons_cons
      _), List.forall_mem_cons.mpr ⟨(p₁.1 r (by simp)).symm, List.forall_mem_cons.mpr
        ⟨(p₂.1 r (by simp)).symm, List.forall_mem_cons.mpr ⟨(p₃.1 r (by simp)).symm, p₄.1⟩⟩⟩⟩
  have coin {u : Word × Nat} (mem : u ∈ r :: (hs ++ s.coins)) :
      u = r ∨ u ∈ hs ∨ u ∈ s.coins := by simpa using mem
  have fresh {u : Word × Nat} (mem : u ∈ r :: (hs ++ s.coins)) :
      Fresh G H.entry.mem m H.old u := by
    rcases coin mem with rfl | mem | mem
    · exact fun x hit => by
        obtain ⟨one, two, three, four⟩ := run.now.made u new x hit
        refine ⟨one, two, three, fun live => ?_⟩
        obtain ⟨_, bad, _⟩ := four live
        cases bad
    · exact fun x hit => ⟨((guest u mem).1 x hit).1, ((guest u mem).1 x hit).2.1,
        (run.now.held u (hosted mem) x hit).live, fun live => absurd live (mine mem hit)⟩
    · exact run.fresh u (BestStore.coins_sub mem)
  have off {u : Word × Nat} (mem : u ∈ r :: (hs ++ s.coins)) : Off G u := by
    rcases coin mem with rfl | mem | mem
    · exact run.now.above new
    · intro x hit
      by_contra! both
      exact mine mem hit (run.now.first.stack x (by omega) (by omega))
    · exact run.index.off u (BestStore.coins_sub mem)
  have away {u : Word × Nat} (mem : u ∈ r :: (hs ++ s.coins)) :
      Away u (holdRanges H.i H.v f ++ H.kept) := by
    rcases coin mem with rfl | mem | mem
    · refine fun w at_ => (List.mem_append.mp at_).elim (order.2 w) fun at_ => ?_
      exact (run.clear w (List.mem_append_right _ at_) u own).symm
    · refine fun w at_ => (List.mem_append.mp at_).elim (fun at_ => ?_) fun at_ => ?_
      · exact run.clear u (List.mem_append_left _ mem) w (inner at_)
      · exact (guest u mem).2.2 w (List.mem_append_right _ at_)
    · exact fun w at_ => run.pool.away u (BestStore.coins_sub mem) w (wide at_)
  have more {u : Word × Nat} (mem : u ∈ BestStore.ranges { s with coins := r :: (hs ++ s.coins) }) :
      u ∈ r :: (hs ++ s.coins) ∨ u ∈ s.others := BestStore.mem_renew.mp mem
  refine ⟨⟨run.now.less (fun u mem => ⟨u, inner mem, .refl⟩) (fun u mem => ⟨u, wide mem, .refl⟩)
    (fun u mem => ⟨u, mem, .refl⟩) le_rfl le_rfl, ⟨fun u mem => ?_, fun u mem => ?_,
      fun u mem => ?_, fun u mem => ?_⟩, fun u mem => ?_, run.site, run.off, order.1,
      fun u mem w at_ => run.clear u (List.mem_append_right _ mem) w (inner at_),
      fun u mem => same_trans (old u mem) (run.quiet u (List.mem_append_right _ mem)),
        run.top, run.thread, run.index.renew (fun u mem => ?_) fun u mem => off mem⟩, held⟩
  · rcases more mem with mem | mem
    · rcases coin mem with rfl | mem | mem
      · exact run.now.able u own
      · exact (guest u mem).2.1
      · exact run.pool.able u (BestStore.coins_sub mem)
    · exact run.pool.able u (BestStore.others_sub mem)
  · rcases more mem with mem | mem
    · rcases coin mem with rfl | mem | mem
      · exact run.now.held u (List.mem_append_left _ own)
      · exact run.now.held u (hosted mem)
      · exact run.pool.held u (BestStore.coins_sub mem)
    · exact run.pool.held u (BestStore.others_sub mem)
  · rcases more mem with mem | mem
    · rcases coin mem with rfl | mem | mem
      · exact run.now.mine u own
      · exact fun x hit safe _ => mine mem hit safe.live
      · exact run.pool.mine u (BestStore.coins_sub mem)
    · exact run.pool.mine u (BestStore.others_sub mem)
  · rcases more mem with mem | mem
    · exact away mem
    · exact fun w at_ => run.pool.away u (BestStore.others_sub mem) w (wide at_)
  · rcases more mem with mem | mem
    · exact fresh mem
    · exact run.fresh u (BestStore.others_sub mem)
  · rcases coin mem with rfl | mem | mem
    · exact fun w at_ => (run.pool.away w (BestStore.others_sub at_) u
        (List.mem_append_left _ own)).symm
    · exact fun w at_ => (guest u mem).2.2 w (List.mem_append_left _ (BestStore.others_sub at_))
    · exact run.index.far u mem

end BtcLean.Impl.ISA.RV64.Chain
