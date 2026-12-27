import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCount
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheEdited

/-!
# A coin leaves the cache

`SpendCoin` moves the coin of an entry to an object of its caller. The block of the script is not a
part of the cache then.

Checked claims:

* `CacheHolds.lend`: the cache without the coin, and the object with the coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- An entry whose coin object is in the hands of another function. -/
abbrev Entry.lend (x : Entry) : Entry := { x with coin := none, lent := true }

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)}
  {B : CoinBase p H} {v w a : Word}
  {coins under : UtxoSet} {s : CacheShape} {x : Entry} {xs ys : List Entry} {c : Coin}
  {G : List (Word × Nat)} {m heap : Memory}

/-- The object at `a` has the bytes of the object at `x`, which has no script now. -/
structure CoinTaken (a x v : Word) (m heap : Memory) : Prop where
  /-- What has changed. -/
  changes : Changes [(a, 48), (v + 448#64, 8), (x + 72#64, 48)] m heap
  /-- The amount and the script. -/
  copy : Copy m heap a (x + 72#64) 40
  /-- The height and the coinbase bit. -/
  origin : readLE heap (a + 40#64) 4 = readLE m (x + 112#64) 4
  /-- The old object has no script. -/
  size : readLE heap (x + 108#64) 4 = 0#64

/-- The coin of the entry `x` moves to the object at `a`. -/
theorem CacheHolds.lend (h : CacheHolds p H slots B v coins s w under G m)
    (order : s.entries = xs ++ x :: ys) (some : x.coin = some c)
    (move : CoinTaken a x.node v m heap) (own : Owned p.readable p.writable 8 (a, 48))
    (taken : H.Owned m a 48)
    (off : ∀ f ∈ s.ranges v ++ G, Apart f (a, 48)) :
    ∃ d, TempCoin p H a c d heap ∧
      CacheAt p H v (s.renewed (xs ++ x.lend :: ys) s.ring) heap ∧
      CacheBelow p H slots B v w under ((s.renewed (xs ++ x.lend :: ys) s.ring).ranges v) G heap ∧
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [(a, 48)] 0 m
        ((s.renewed (xs ++ x.lend :: ys) s.ring).ranges v ++ G ++ coinBlock d c) heap ∧
      ∀ b ∈ coinBlock d c, ∀ f ∈ (s.renewed (xs ++ x.lend :: ys) s.ring).ranges v ++ G,
        Apart f b := by
  obtain ⟨changes, copy, origin, size⟩ := move
  have cache := h.cache
  have at_ : x ∈ s.entries := order ▸ by simp
  have entry := cache.entries x at_
  have node := cache.node_object at_
  have coinPart : Part (x.node + 72#64, 48) x.range := part_slice (o := 72) (by omega)
  have countPart : Part (v + 448#64, 8) (v, 456) := part_slice (o := 448) (by omega)
  have offC := fun f mem => (off f (List.mem_append_left _ mem)).symm
  have since := Since.changes (H := H) changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨taken, taken_part cache.taken countPart, taken_part entry.taken coinPart⟩)
  have same : Frozen p m heap := changes_frozen changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨own.write, cache.object.write.field 448 8 (by omega),
      entry.own.write.field 72 48 (by omega)⟩)
  have at' := entry.coin
  unfold EntryCoin at at'
  rw [some] at at'
  have blocks : x.blocks = coinBlock x.place c := by rw [Entry.blocks, some]
  have script : ∀ b ∈ x.blocks, ∀ q ∈ [] ++ [(a, 48), (v + 448#64, 8), (x.node + 72#64, 48)],
      Apart q b := fun b mem => by
    have away := cache.script_off at_ mem
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    refine ⟨CacheShape.block_off at_ offC b mem, (away _ (.head _)).mono countPart, ?_⟩
    exact ((cache.pooled.off (CacheShape.range_mem at_) fun f inside => (away f (.tail _
      (List.mem_append_left _ inside))).symm).symm).mono coinPart
  obtain ⟨d, moved, eq⟩ := at'.moved since.plain (blocks ▸ script) own (since.plain.owned
    (F := []) taken (by simp)) copy (by rw [BitVec.add_assoc]; exact origin)
  have new := cache.swapped (F := []) (y := x.lend) order since.plain (by simp) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨.inl offC, .inr (.inr (.inl .refl)), .inr (.inr (.inr .refl))⟩) rfl rfl rfl rfl
    (.inl rfl) (by simp [Entry.blocks])
  have here : (s.renewed (xs ++ x :: ys) s.ring).ranges v = s.ranges v := by
    rw [← order]
    rfl
  have old (f : Word × Nat) : f ∈ s.ranges v ↔ f ∈ coinBlock d c ∨
      f ∈ (s.renewed (xs ++ x.lend :: ys) s.ring).ranges v := by
    rw [← here, CacheShape.ranges_split.mem_iff, CacheShape.ranges_split.mem_iff, eq, ← blocks]
    simp [Entry.blocks]
  have length : (xs ++ x.lend :: ys).length = s.entries.length := by simp [order]
  obtain ⟨f, inside, part⟩ := cache.cell_inside (CacheShape.range_mem at_)
  obtain ⟨below, step⟩ := h.toCacheBelow.edited (S := [(a, 48)]) cache new length since same (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨.inr ⟨_, .head _, .refl⟩, .inl ⟨_, .head _, countPart⟩,
      .inl ⟨f, inside, coinPart.trans part⟩⟩)
    (List.forall_mem_singleton.mpr fun f mem => (off f mem).symm) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨(offC _ (.head _)).mono_right (.head (by omega)), by region,
        (node.symm.mono coinPart).mono_right (.head (by omega))⟩)
    fun y _ out => outside_iff.mpr fun f mem => outside_iff.mp out f ((old f).mpr (.inr mem))
  refine ⟨d, moved, new, below, { step with spread := fun y _ out => ?_ }, fun b mem f inside => ?_⟩
  · have out := outside_iff.mp out
    refine outside_iff.mpr fun f mem => out f ?_
    simp only [List.mem_append] at mem ⊢
    rw [old]
    tauto
  · rcases List.mem_append.mp inside with inside | inside
    · rw [CacheShape.ranges_split.mem_iff] at inside
      exact cache.blocks_off order b (by rwa [blocks, ← eq]) f (by
        simpa [Entry.blocks] using inside)
    · exact (h.apart b ((old b).mpr (.inl mem)) f inside).symm

end BtcLean.Impl.ISA.RV64.Chain
