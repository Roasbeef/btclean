import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relinked

/-!
# The coin cache with a new bucket array

Checked claims:

* `Relinked.cache`: the cache is complete when the object has the address and the size of the new
  array.
* `CacheAt.rehash_inside`, `CacheAt.rehash_extra`: the function changes parts of the cache, but no
  cell that waits for an entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {es : List Entry} {q : Word × Nat}

/-- What the function may change apart from the stack. -/
def rehashWork (v : Word) (s : CacheShape) : List (Word × Nat) :=
  (v + 392#64, 24) :: (workOf v s ++ s.small)

/-- The parts of a cache with another array for `n` buckets. -/
def CacheShape.rehashed (s : CacheShape) (n : Nat) (b : Word) (es : List Entry)
    (free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat)) :
    CacheShape :=
  { s with
    array := b, count := n, entries := es, free := free, rest := rest, links := links,
    chunks := chunks }

/-- The result of the function. -/
def Rehashed (p : Permissions) (H : Heap (Data p)) (v : Word) (s : CacheShape) (n : Nat)
    (r : Nat → Word) (m out : Memory) : Prop :=
  (∃ b es free rest links chunks, es.Perm s.entries ∧
    CacheAt p H v (s.rehashed n b es free rest links chunks) out ∧
    Spread H m (s.ranges v) ((s.rehashed n b es free rest links chunks).ranges v)) ∧
  Since H s.large ((r 2 - 4256#64, 4256) :: rehashWork v s) (arrayCost n) m out

/-- A large array is apart from the other parts of the cache. -/
theorem CacheAt.large_off (h : CacheAt p H v s m) (mem : q ∈ s.large) :
    ∀ f ∈ (v, 456) :: (poolParts s.pool s.links s.chunks ++ s.entries.flatMap Entry.blocks),
      Apart q f := by
  have apart := List.pairwise_append.mp (List.pairwise_cons.mp h.apart).2
  intro f inside
  rcases List.mem_cons.mp inside with rfl | inside
  · exact (h.object_off q (List.mem_append_right _ (List.mem_append_left _ mem))).symm
  rcases List.mem_append.mp inside with inside | inside
  · exact (apart.2.2 f inside q (List.mem_append_left _ mem)).symm
  · exact (List.pairwise_append.mp apart.2.1).2.2 q mem f inside

/-- The work of the function is inside the cache. -/
theorem CacheAt.rehash_inside (h : CacheAt p H v s m) :
    ∀ q ∈ rehashWork v s, ∃ f ∈ s.ranges v, Part q f := by
  intro q mem
  simp only [rehashWork, List.mem_append, List.mem_cons] at mem
  rcases mem with rfl | mem | mem
  · exact ⟨_, .head _, part_slice (o := 392) (by omega)⟩
  · exact h.work_inside q mem
  · exact h.cell_inside (CacheShape.cell_mem (List.mem_append_left _ mem))

/-- The cells that hold no entry are apart from the work of the function. -/
theorem CacheAt.rehash_extra (h : CacheAt p H v s m) (mem : q ∈ s.extra) :
    ∀ w ∈ s.large ++ rehashWork v s, Apart w q := by
  intro w inside
  have cell : q ∈ s.cells := CacheShape.lone_cell (List.mem_append_right _ mem)
  simp only [rehashWork, List.mem_append, List.mem_cons] at inside
  rcases inside with inside | rfl | inside | inside
  · exact h.pooled.off (CacheShape.cell_mem cell) fun f at_ => h.large_off inside f (.tail _
      (List.mem_append_left _ at_))
  · exact (h.pooled.off (CacheShape.cell_mem cell) h.pool_off).mono
      (part_slice (o := 392) (by omega))
  · exact h.work_cell (List.mem_append_right _ mem) w inside
  · exact (List.pairwise_append.mp h.cells_apart).2.2 w inside q (List.mem_append_right _ mem)

/-- The function changes only ranges of the table and the stack. -/
theorem CacheRehashSite.range (site : CacheRehashSite p lib H v s n cell r m)
    (mem : q ∈ s.large ++ (r 2 - 4256#64, 4256) :: rehashWork v s) : TableRange v s q := by
  simp only [rehashWork, List.mem_append, List.mem_cons] at mem
  rcases mem with mem | rfl | rfl | mem | mem
  · exact .inr (.inr (.inr (.inr (site.cache.large_off mem))))
  · refine .inr (.inr (.inr (.inr fun f mem => site.off f ?_)))
    simp only [CacheShape.ranges, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  · exact .inl (.head (by omega))
  · exact work_range mem
  · exact .inr (.inr (.inr (.inl ⟨q, List.mem_append_left _ mem, .refl⟩)))

/-- The cache with the new array. -/
theorem Relinked.cache (site : CacheRehashSite p lib H v s n cell r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinked p lib H cell v s b n name r m es u heap)
    (changes : Changes [(v + 392#64, 16)] heap out) (array : readLE out (v + 392#64) 8 = b)
    (count : readLE out (v + 400#64) 8 = BitVec.ofNat 64 n) : Rehashed p H v s n r m out := by
  obtain ⟨held, since, order, own, origin, ⟨⟨free', rest', links', chunks', pool, spread, far⟩,
    block⟩, row, -, -, -, -⟩ := now
  have cache := site.cache
  have object := cache.object
  have many := site.many
  have front : Part (v + 392#64, 16) (v, 456) := by region
  have large_gone (g : Word × Nat) (mem : g ∈ s.large) : 0 < g.2 := by
    unfold CacheShape.large at mem
    split at mem
    · rw [List.mem_singleton.mp mem]
      dsimp only
      omega
    · simp at mem
  have gone : ∀ f ∈ s.large, ∀ g ∈ (v, 456) :: poolParts s.pool s.links s.chunks, Apart f g :=
    fun f mem g inside => cache.large_off mem g (by
      simp only [List.mem_cons, List.mem_append] at inside ⊢
      tauto)
  have thick {out : Memory} (step : Since H s.large ((r 2 - 4256#64, 4256) :: rehashWork v s)
      (arrayCost n) m out) := step.through (F := s.large) (fun g mem => ⟨g, mem, .refl⟩) large_gone
        step.room
  replace since : Since H s.large ((r 2 - 4256#64, 4256) :: rehashWork v s) (arrayCost n) m
      heap := by
    refine since.parts fun q mem => ⟨q, ?_, .refl⟩
    simp only [rehashWork, List.mem_cons] at mem ⊢
    tauto
  have mine : H.Owned heap v 456 := (thick since).owned cache.taken fun f mem =>
    gone f mem _ (.head _)
  have store := one_since changes (taken_part mine front)
  have final : Since H s.large ((r 2 - 4256#64, 4256) :: rehashWork v s) (arrayCost n) m out :=
    since.after store (List.forall_mem_singleton.mpr
      (.inl ⟨_, .tail _ (.head _), .head (by omega)⟩))
  have step := thick final
  have range (q : Word × Nat) (mem : q ∈ s.large ++ (r 2 - 4256#64, 4256) :: rehashWork v s) :
      TableRange v s q := site.range mem
  have off : ∀ f ∈ poolParts s.pool links' chunks', Apart (v, 456) f := fun f mem =>
    (spread.apart cache.taken (fun g inside => (cache.pool_off g inside).symm) f mem).symm
  have pool := pool.through (F := []) store.plain (by simp) (List.forall_mem_singleton.mpr
    (.inr fun f mem => (off f mem).mono front))
  have zone := cache.zone own origin (by omega) site.few site.setting.host.null
  have links (y : Word) (mem : y ∈ (v + 408#64) :: es.map Entry.node) : Copy heap out y y 8 := by
    refine changes_copy changes (List.forall_mem_singleton.mpr ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact ((cache.pooled.off (CacheShape.range_mem (order.mem_iff.mp at_)) cache.pool_off).mono
        front).mono_right (.head (by omega))
  have table := row.copied (links _ (.head _)) (fun y mem => links y (.tail _ mem))
    (changes_copy changes (List.forall_mem_singleton.mpr ((origin.apart (q := (v, 456)) cache.taken
      fun w mem => ((cache.pooled.idle mem).2.2 _ cache.pool_off).symm).symm.mono front)))
    fun y _ => Nat.mod_lt _ zone.some
  have word (o k : Nat) (fit : o + k ≤ 392) := cache.kept_word step range fit
  have tail : Copy m out (v + 416#64) (v + 416#64) 16 := by
    have whole : Part (v + 416#64, 16) (v, 456) := by region
    refine step.copy (taken_part cache.taken whole) fun q mem => ?_
    simp only [rehashWork, List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | rfl | mem | mem
    · exact (gone q mem _ (.head _)).mono_right whole
    · exact (site.off _ (.head _)).mono_right whole
    · region
    · exact cache.work_object (.inr (.head (by omega))) q mem
    · exact (cache.pooled.off (CacheShape.cell_mem (List.mem_append_left _ mem))
        cache.pool_off).symm.mono_right whole
  have size : readLE out (v + 416#64) 8 = BitVec.ofNat 64 s.entries.length :=
    (read_copied (copy_head tail (by omega))).trans cache.size
  have factor : readLE out (v + 424#64) 4 = 1065353216#64 := by
    have := read_copied (copy_slice tail (o := 8) (k := 4) (by omega))
    rw [BitVec.add_assoc] at this
    exact this.trans cache.factor
  have length := order.length_eq
  have blocks : (es.flatMap Entry.blocks).Perm (s.entries.flatMap Entry.blocks) :=
    order.flatMap_right _
  have small : (s.rehashed n b es free' rest' links' chunks').small = arrayCell n b := by
    unfold CacheShape.small arrayCell
    by_cases few : n ≤ 18
    · rw [ite_eq_left few]
      exact ite_eq_left ⟨by dsimp only [CacheShape.rehashed]; omega, few⟩
    · rw [ite_eq_right few]
      exact ite_eq_right fun both => few both.2
  have cells : (s.rehashed n b es free' rest' links' chunks').cells.Perm
      (arrayCell n b ++ (s.entries.map Entry.range ++ s.extra)) := by
    rw [CacheShape.cells, small]
    exact .append_left _ (.append_right _ (order.map _))
  have large : ∀ c ∈ (s.rehashed n b es free' rest' links' chunks').large,
      18 < n ∧ c = (b, 8 * n) := by
    intro c mem
    unfold CacheShape.large at mem
    split at mem
    · exact ⟨‹_›, List.mem_singleton.mp mem⟩
    · simp at mem
  refine ⟨⟨b, es, free', rest', links', chunks', order, ?_, ?_⟩, final⟩
  · exact
      { object := object
        taken := step.owned cache.taken fun f mem => gone f mem _ (.head _)
        k0 := (word 368 8 (by omega)).trans cache.k0
        k1 := (word 376 8 (by omega)).trans cache.k1
        pool := (word 384 8 (by omega)).trans cache.pool
        array := array
        count := count
        size := size.trans (congrArg _ length.symm)
        factor := factor
        some := by dsimp only [CacheShape.rehashed]; omega
        few := site.few
        less := length ▸ cache.less
        owned := own
        held := by
          by_cases few : n ≤ 18
          · exact .inr (.inl ⟨by dsimp only [CacheShape.rehashed]; omega, few⟩)
          · obtain ⟨live, some, -⟩ := block (by omega)
            exact .inr (.inr ⟨by dsimp only [CacheShape.rehashed]; omega,
              store.blocks b (8 * n) (by omega) some live (by simp), some⟩)
        row := ⟨_, table, fun e mem => by
          rw [slotIn, named e (order.mem_iff.mp mem)]
          rfl⟩
        entries := fun e mem => cache.kept_entry step range gone (order.mem_iff.mp mem)
        distinct := ((order.map Entry.key).nodup_iff).mpr cache.distinct
        ring := cache.kept_ring step range
        once := cache.once
        ringed := fun q => (cache.ringed q).trans
          ⟨fun ⟨e, mem, all⟩ => ⟨e, order.mem_iff.mpr mem, all⟩,
            fun ⟨e, mem, all⟩ => ⟨e, order.mem_iff.mp mem, all⟩⟩
        pooled := pool.perm cells
        apart := cache.ranges_new blocks pool.parts spread fun c mem f inside => by
          obtain ⟨more, rfl⟩ := large c mem
          simp only [List.mem_cons, List.mem_append] at inside
          rcases inside with rfl | inside | inside
          · exact ((block more).2.2.apart cache.taken).symm
          · exact far more f inside
          · obtain ⟨e, at_, inside⟩ := List.mem_flatMap.mp inside
            exact ((block more).2.2.apart (cache.script_taken at_ inside)).symm }
  · intro x taken out
    have old := outside_iff.mp out
    refine outside_iff.mpr fun f mem hit => ?_
    simp only [CacheShape.ranges, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | mem | mem | mem
    · exact old _ (.head _) hit
    · exact outside_iff.mp (spread x taken (outside_iff.mpr fun g inside => old g (.tail _
        (List.mem_append_left _ inside)))) f mem hit
    · obtain ⟨more, rfl⟩ := large f mem
      exact (block more).2.2 x hit taken
    · exact old f (.tail _ (List.mem_append_right _ (List.mem_append_right _
        (blocks.mem_iff.mp mem)))) hit

end BtcLean.Impl.ISA.RV64.Chain
