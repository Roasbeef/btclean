import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable

/-!
# The memory counter of a coin cache

The cache counts the bytes of the scripts of its entries. The proofs say nothing about the value.

Checked claims:

* `CacheAt.counted`: the table is complete after a change of the counter and of the stack.
* `CacheBelow.quiet`: the view below survives such a change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {under : UtxoSet} {s : CacheShape} {e : Entry} {xs ys : List Entry} {ring : List Word}
  {G : List (Word × Nat)} {S : Word × Nat} {m heap : Memory}

/-- The block of an entry is apart from the other ranges of the cache. -/
theorem CacheAt.blocks_off (h : CacheAt p H v s m) (order : s.entries = xs ++ e :: ys) :
    ∀ b ∈ e.blocks, ∀ f ∈ (s.renewed (xs ++ ys) ring).ranges v, Apart f b := by
  have apart := h.apart
  rw [show s.ranges v = (s.renewed (xs ++ e :: ys) ring).ranges v by
    rw [CacheShape.ranges, CacheShape.ranges, order]
    rfl] at apart
  have apart := (CacheShape.ranges_split.pairwise_iff (R := Apart) fun gap => gap.symm).mp apart
  exact fun b one f two => ((List.pairwise_append.mp apart).2.2 b one f two).symm

/-- The counter and the stack `S` have changed. -/
theorem CacheAt.counted (h : CacheAt p H v s m) (order : s.entries = xs ++ e :: ys)
    (changes : Changes [S, (v + 448#64, 8)] m heap) (own : H.Owned m S.1 S.2)
    (off : ∀ f ∈ s.ranges v, Apart S f) : CacheAt p H v s heap := by
  have step := Since.changes (H := H) changes (List.forall_mem_cons.mpr ⟨own,
    List.forall_mem_singleton.mpr (taken_part h.taken (part_slice (o := 448) (by omega)))⟩)
  have entry := h.kept_entry (F := []) step.plain (e := e) (List.forall_mem_cons.mpr
    ⟨.inr (.inr (.inr (.inr fun f mem => off f (by
      simp only [CacheShape.ranges, List.mem_cons, List.mem_append] at mem ⊢
      tauto)))), List.forall_mem_singleton.mpr (.inl (by region))⟩) (by simp) (order ▸ by simp)
  have := h.swapped (F := []) (y := e) order step.plain (by simp) (List.forall_mem_cons.mpr
    ⟨.inl off, List.forall_mem_singleton.mpr (.inr (.inr (.inl .refl)))⟩) rfl rfl rfl rfl
    entry.coin (h.blocks_off order)
  rwa [← order] at this

/-- The view below the cache and its first words after such a change. -/
theorem CacheBelow.quiet {F : List (Word × Nat)} (h : CacheBelow p H B v w under F G m)
    (object : (v, 456) ∈ F) (taken : H.Owned m v 456)
    (changes : Changes [S, (v + 448#64, 8)] m heap) (own : H.Owned m S.1 S.2)
    (same : Frozen p m heap) (off : ∀ f ∈ F ++ G, Apart S f) :
    CacheBelow p H B v w under F G heap ∧ ∀ k, B.room w m k → B.room w heap k := by
  have step := Since.changes (H := H) changes (List.forall_mem_cons.mpr ⟨own,
    List.forall_mem_singleton.mpr (taken_part taken (part_slice (o := 448) (by omega)))⟩)
  have clear : ∀ q ∈ [S, (v + 448#64, 8)], ∀ g ∈ G, Apart q g := List.forall_mem_cons.mpr
    ⟨fun g mem => off g (List.mem_append_right _ mem), List.forall_mem_singleton.mpr
      fun g mem => (h.apart _ object g mem).mono (part_slice (o := 448) (by omega))⟩
  have object := off _ (List.mem_append_left _ object)
  have low : Copy m heap v v 16 := changes_copy changes (List.forall_mem_cons.mpr
    ⟨object.mono_right (.head (by omega)), List.forall_mem_singleton.mpr (by region)⟩)
  exact h.own (c := 0) (F' := F) (step.plain) same .refl low clear

/-- The whole cache after such a change. -/
theorem CacheHolds.counted {coins : UtxoSet} (h : CacheHolds p H B v coins s w under G m)
    (order : s.entries = xs ++ e :: ys) (changes : Changes [S, (v + 448#64, 8)] m heap)
    (own : H.Owned m S.1 S.2) (write : Span p.writable S.1 S.2)
    (off : ∀ f ∈ s.ranges v ++ G, Apart S f) : CacheHolds p H B v coins s w under G heap ∧
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [S] 0 m (s.ranges v ++ G) heap := by
  have same : Frozen p m heap := changes_frozen changes (List.forall_mem_cons.mpr ⟨write,
    List.forall_mem_singleton.mpr (h.cache.object.write.field 448 8 (by omega))⟩)
  have cache := h.cache.counted order changes own fun f mem => off f (List.mem_append_left _ mem)
  obtain ⟨below, room⟩ := h.toCacheBelow.quiet (.head _) h.cache.taken changes own same off
  have step := (Since.changes (H := H) changes (List.forall_mem_cons.mpr ⟨own,
    List.forall_mem_singleton.mpr (taken_part h.cache.taken (part_slice (o := 448)
      (by omega)))⟩)).plain.view (F := []) (F' := s.ranges v ++ G) (T := [S]) (by simp)
      (List.forall_mem_cons.mpr ⟨⟨_, by simp, .refl⟩, List.forall_mem_singleton.mpr
        ⟨(v, 456), by simp [CacheShape.ranges], part_slice (o := 448) (by omega)⟩⟩)
  refine ⟨⟨below, cache, h.means⟩, ⟨⟨step.keeps, step.used, step.blocks,
    cacheRoom_step (c := 0) h.below below.below room ?_ ?_⟩, .refl, same⟩⟩
  · rw [cache.count_nat, h.cache.count_nat]
  · rw [cache.size_nat, h.cache.size_nat]
    omega

end BtcLean.Impl.ISA.RV64.Chain
