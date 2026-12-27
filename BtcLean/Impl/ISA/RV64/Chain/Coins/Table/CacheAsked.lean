import BtcLean.Impl.ISA.RV64.Chain.Coins.GetCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheNew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSwap

/-!
# A coin cache after a question to the view below

`FetchCoin` calls `GetCoin` of the view below. The call fills the coin object of the new entry. The
view below may have taken and returned memory.

Checked claims:

* `CacheBelow.asked`: the cache with the new version of the entry, the view below, and the step for
  the cache as a whole.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {under : UtxoSet} {z : CacheShape} {x y : Entry} {xs ys : List Entry}
  {G G' : List (Word × Nat)} {S : Word × Nat} {m heap : Memory}

/-- The entry `x` had no coin. The entry `y` in its place may have one. -/
theorem CacheBelow.asked (h : CacheBelow p H slots B v w under (z.ranges v) G m)
    (cache : CacheAt p H v z m) (order : z.entries = xs ++ x :: ys) (blank : x.coin = none)
    (step : Through H (B.room w) G [S, (x.node + 72#64, 48)] B.cost m heap)
    (same : Frozen p m heap) (base : B.holds w under G' heap)
    (spread : Spread H m G (G' ++ y.blocks)) (off : ∀ f ∈ z.ranges v, Apart S f)
    (gap : ∀ b ∈ y.blocks, ∀ g ∈ G', Apart g b)
    (node : y.node = x.node) (key : y.key = x.key) (dirty : y.dirty = x.dirty)
    (fresh : y.fresh = x.fresh) (coin : EntryCoin p H y heap) :
    CacheAt p H v (z.renewed (xs ++ y :: ys) z.ring) heap ∧
      CacheBelow p H slots B v w under ((z.renewed (xs ++ y :: ys) z.ring).ranges v) G' heap ∧
      ViewStep p H (cacheRoom B v) (z.ranges v ++ G) [S] B.cost m
        ((z.renewed (xs ++ y :: ys) z.ring).ranges v ++ G') heap := by
  have at_ : x ∈ z.entries := order ▸ by simp
  have all : (z.renewed (xs ++ x :: ys) z.ring) = z := by rw [← order]; rfl
  have old : (z.ranges v).Perm ((z.renewed (xs ++ ys) z.ring).ranges v) := by
    have := CacheShape.ranges_split (v := v) (s := z) (xs := xs) (x := x) (ys := ys)
      (ring := z.ring)
    rwa [all, Entry.blocks, blank, List.nil_append] at this
  have new (f : Word × Nat) (mem : f ∈ z.ranges v) : ∀ g ∈ G' ++ y.blocks, Apart g f :=
    spread.apart (cache.all_taken f mem) fun g inside => (h.apart f mem g inside).symm
  have coins : Part (x.node + 72#64, 48) x.range := part_slice (o := 72) (by omega)
  have cache' := cache.swapped (y := y) order step
    (fun g mem f inside => (h.apart f inside g mem).symm)
    (List.forall_mem_cons.mpr ⟨.inl off, List.forall_mem_singleton.mpr
      (.inr (.inr (.inr .refl)))⟩) node key dirty fresh coin
    fun b mem f inside => (new f (old.mem_iff.mpr inside) b (List.mem_append_right _ mem)).symm
  have low : Copy m heap v v 16 := step.copy (taken_part cache.taken (.head (by omega)))
    fun q mem => by
      refine Apart.mono_right ?_ (Part.head (a := v) (show 16 ≤ 456 by omega))
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.apart _ (.head _) q mem).symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact off _ (.head _)
        · exact (cache.node_object at_).symm.mono coins
  have below : readLE heap (v + 8#64) 8 = w :=
    (read_copied (copy_slice low (o := 8) (k := 8) (by omega))).trans h.below
  refine ⟨cache', ⟨below, base, fun f mem g inside => ?_, ?_⟩, ?_, fun a own out => ?_, same⟩
  · rcases List.mem_append.mp (CacheShape.ranges_split.mem_iff.mp mem) with mem | mem
    · exact (gap f mem g inside).symm
    · exact (new f (old.mem_iff.mpr mem) g (List.mem_append_left _ inside)).symm
  · rw [read_copied (copy_head low (k := 8) (by omega))]
    exact h.virtual.frozen same
  · obtain ⟨f, inside, part⟩ := cache.cell_inside (CacheShape.range_mem at_)
    have whole := step.view (F' := z.ranges v ++ G) (T := [S])
      (fun f mem => ⟨f, List.mem_append_right _ mem, .refl⟩)
      (List.forall_mem_cons.mpr ⟨⟨S, by simp, .refl⟩, List.forall_mem_singleton.mpr
        ⟨f, by simp [inside], coins.trans part⟩⟩)
    refine ⟨whole.keeps, whole.used, whole.blocks,
      cacheRoom_step h.below below step.room ?_ ?_⟩
    · rw [cache'.count_nat, cache.count_nat]
      exact Nat.le_refl _
    · rw [cache'.size_nat, cache.size_nat, order]
      simp [CacheShape.renewed]
  · obtain ⟨one, two⟩ := outside_append.mp out
    obtain ⟨three, four⟩ := outside_append.mp (spread a own two)
    refine outside_append.mpr ⟨outside_iff.mpr fun f mem => ?_, three⟩
    rcases List.mem_append.mp (CacheShape.ranges_split.mem_iff.mp mem) with mem | mem
    · exact outside_iff.mp four f mem
    · exact outside_iff.mp one f (old.mem_iff.mpr mem)

end BtcLean.Impl.ISA.RV64.Chain
