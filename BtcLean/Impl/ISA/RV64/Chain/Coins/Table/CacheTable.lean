import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheBelow
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheKept

/-!
# Steps of the table of a coin cache

A function of the table takes memory for new entries and for a larger array. The view below does
not change. The larger arrays come out of the reserve of the cache.

Checked claims:

* `CacheBelow.table`: the view below after such a step, and the step for the cache as a whole.
* `CacheAt.all_taken`: every range of the cache is in use.
* `Spread.beside`: other ranges next to those of the table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {under : UtxoSet} {F F' G G' S : List (Word × Nat)} {s z : CacheShape} {c d : Nat}
  {m heap : Memory}

/-- The bytes outside two lists of ranges. -/
theorem outside_append {x : Word} : Outside (F ++ G) x ↔ Outside F x ∧ Outside G x := by
  simp only [outside_iff, List.mem_append, or_imp, forall_and]

/-- New ranges in two parts of a view. -/
theorem Spread.both (h : Spread H m F F') (k : Spread H m G G') :
    Spread H m (F ++ G) (F' ++ G') := fun x own out =>
  have out := outside_append.mp out
  outside_append.mpr ⟨h x own out.1, k x own out.2⟩

/-- Other ranges stay the same. -/
theorem Spread.beside (h : Spread H m F F') : Spread H m (F ++ G) (F' ++ G) := h.both .refl

/-- The number of buckets as a number. -/
theorem CacheAt.count_nat (h : CacheAt p H v s m) :
    (readLE m (v + 400#64) 8).toNat = s.count := by
  have few := h.few
  rw [h.count, BitVec.toNat_ofNat]
  omega

/-- The number of entries as a number. -/
theorem CacheAt.size_nat (h : CacheAt p H v s m) :
    (readLE m (v + 416#64) 8).toNat = s.entries.length := by
  have less : s.entries.length ≤ 8388600 := h.less
  rw [h.size, BitVec.toNat_ofNat]
  omega

/-- Every range of the cache is in use. -/
theorem CacheAt.all_taken (h : CacheAt p H v s m) : ∀ f ∈ s.ranges v, H.Owned m f.1 f.2 := by
  intro f mem
  simp only [CacheShape.ranges, poolParts, List.mem_cons, List.mem_append, List.mem_flatMap] at mem
  rcases mem with rfl | (rfl | mem) | mem | ⟨e, inside, mem⟩
  · exact h.taken
  · exact h.pooled.taken
  · exact H.inside _ _ _ (h.pooled.blocks f (List.mem_append.mpr mem)).2.1
  · unfold CacheShape.large at mem
    split at mem
    · rw [List.mem_singleton.mp mem]
      exact h.array_taken
    · simp at mem
  · exact h.script_taken inside mem

/-- A step of the table with `c` requests and at most `d` new entries. The ranges `F` of the table
are those of the cache, and sometimes a script that no entry has any more. -/
theorem CacheBelow.table (h : CacheBelow p H B v w under F G m)
    (old : CacheAt p H v s m) (new : CacheAt p H v z heap)
    (step : ViewStep p H H.room F S c m F' heap)
    (low : Copy m heap v v 16) (off : ∀ q ∈ S, ∀ g ∈ G, Apart q g)
    (cost : c + reserve z.count ≤ d + reserve s.count)
    (size : z.entries.length ≤ s.entries.length + d) :
    CacheBelow p H B v w under F' G heap ∧
      ViewStep p H (cacheRoom B v) (F ++ G) S d m (F' ++ G) heap := by
  obtain ⟨below, room⟩ := h.own step.through step.still step.spread low off
  have whole := step.through.view (F' := F ++ G) (T := S)
    (fun f mem => ⟨f, List.mem_append_left _ mem, .refl⟩)
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  refine ⟨below, ⟨⟨whole.keeps, whole.used, whole.blocks,
    cacheRoom_step h.below below.below room ?_ ?_⟩, step.spread.beside, step.still⟩⟩
  · rwa [new.count_nat, old.count_nat]
  · rwa [new.size_nat, old.size_nat]

end BtcLean.Impl.ISA.RV64.Chain
