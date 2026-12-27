import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Lent

/-!
# The entry with the new coin

Checked claims:

* `StoreLent.filled`: the state after the move of the coin into the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- An entry with another coin, whose script is at `d`. -/
abbrev Entry.filled (x : Entry) (c : Coin) (d : Word) : Entry :=
  { x with coin := some c, place := d, lent := false }

/-- The cache at `v` has the shape `t`. The function has moved the coin from the object at `a` into
the cache. -/
structure StoreFull (p : Permissions) (H : Heap (Data p))
    (slots : Word × Word) (B : CoinBase p H) (v : Word)
    (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat)) (c : Coin) (d a : Word)
    (S : Word × Nat) (m : Memory) (t : CacheShape) (heap : Memory) : Prop where
  /-- The table. -/
  cache : CacheAt p H v t heap
  /-- The view below. -/
  below : CacheBelow p H slots B v w under (t.ranges v) G heap
  /-- What has changed. -/
  step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G ++ coinBlock d c) [S, (a, 48)] 7 m
    (t.ranges v ++ G) heap
  /-- The stack is in use, and it is apart from the view. -/
  stack : H.Owned heap S.1 S.2 ∧ ∀ f ∈ t.ranges v ++ G, Apart f S
  /-- The object of the caller is in use, and it is apart from the view. -/
  object : H.Owned heap a 48 ∧ ∀ f ∈ t.ranges v ++ G, Apart f (a, 48)
  /-- It has no script now. -/
  empty : readLE heap (a + 36#64) 4 = 0#64

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)}
  {B : CoinBase p H} {v w a d : Word}
  {under : UtxoSet} {s z t : CacheShape} {G : List (Word × Nat)} {c : Coin}
  {S : Word × Nat} {xs ys : List Entry} {e : Entry} {m heap out : Memory}

/-- A step from more ranges. -/
theorem ViewStep.more {R : Memory → Nat → Prop} {F F' F'' T : List (Word × Nat)} {k : Nat}
    (h : ViewStep p H R F T k m F' heap) (sub : ∀ f ∈ F, f ∈ F'') :
    ViewStep p H R F'' T k m F' heap where
  through := h.through.view (fun f mem => ⟨f, sub f mem, .refl⟩)
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  spread := fun x own out => h.spread x own (outside_iff.mpr fun f mem =>
    outside_iff.mp out f (sub f mem))
  still := h.still

/-- The function has moved the coin into the entry `e`. -/
theorem StoreLent.filled (h : StoreLent p H slots B v s w under G c d a S m
      (z.renewed (xs ++ e.lend :: ys) z.ring) [] heap)
    (changes : Changes [(a + 36#64, 4), (e.node + 72#64, 48)] heap out)
    (copy : Copy heap out (e.node + 72#64) a 40)
    (origin : readLE out (e.node + 112#64) 4 = readLE heap (a + 40#64) 4)
    (empty : readLE out (a + 36#64) 4 = 0#64) :
    ∃ d', coinBlock d' c = coinBlock d c ∧ StoreFull p H slots B v s w under G c d a S m
      (z.renewed (xs ++ e.filled c d' :: ys) z.ring) out := by
  have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
    simp [CacheShape.renewed]
  have entry := h.cache.entries _ at_
  have own : Owned p.readable p.writable 8 (e.node, 120) := entry.own
  have coinPart : Part (e.node + 72#64, 48) e.range := part_slice (o := 72) (by omega)
  have sizePart : Part (a + 36#64, 4) (a, 48) := part_slice (o := 36) (by omega)
  obtain ⟨f, inside, whole⟩ := h.cache.cell_inside (CacheShape.range_mem at_)
  have two {P : Word × Nat → Prop} (one : P (a + 36#64, 4)) (two : P (e.node + 72#64, 48)) :
      ∀ q ∈ [(a + 36#64, 4), (e.node + 72#64, 48)], P q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨one, two⟩
  have since := Since.changes (H := H) changes (two (P := fun q => H.Owned heap q.1 q.2)
    (taken_part h.object.taken sizePart) (taken_part entry.taken coinPart))
  have still : Frozen p heap out := changes_frozen changes (two
    (P := fun q => Span p.writable q.1 q.2) (h.object.object.write.field 36 4 (by omega))
    (own.write.field 72 48 (by omega)))
  have rangesOff := fun q mem => h.objectOff q (List.mem_append_left _ mem)
  have objectV : ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v, Apart (a, 48) f :=
    fun f mem => (rangesOff f (by simp [mem])).symm
  have blockOff : ∀ q ∈ coinBlock d c, ∀ f ∈ [] ++ [(a + 36#64, 4), (e.node + 72#64, 48)],
      Apart f q := fun q mem => two
    ((h.blockOff q mem _ (by simp)).mono sizePart)
    ((h.cache.node_off at_ fun g at_ => (h.blockOff q mem g (by simp [at_])).symm).symm.mono
      coinPart)
  obtain ⟨d', moved, eq⟩ := h.object.moved since.plain blockOff (b := e.node + 72#64)
    (by region) (since.plain.owned (F := []) (taken_part entry.taken coinPart) (by simp)) copy
    (by rw [BitVec.add_assoc]; exact origin)
  refine ⟨d', eq, ?_⟩
  have subset {f : Word × Nat} (mem : f ∈ (z.renewed (xs ++ ys) z.ring).ranges v) :
      f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v := by
    rw [CacheShape.ranges_split.mem_iff]
    exact List.mem_append_right _ mem
  have cache := h.cache.swapped (F := []) (y := e.filled c d') rfl since.plain (by simp)
    (two (.inl fun f mem => (objectV f mem).mono sizePart) (.inr (.inr (.inr .refl)))) rfl rfl rfl
    rfl moved fun b mem f at_ => h.blockOff b (by
      have mem : b ∈ coinBlock d' c := mem
      rwa [eq] at mem) f (by simp [subset at_])
  have base : CacheBelow p H slots B v w under
      ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ coinBlock d c) G heap := by
    refine { h.below with apart := fun f mem g at_ => ?_ }
    rcases List.mem_append.mp mem with mem | mem
    · exact h.below.apart f (by simp [mem]) g at_
    · exact (h.blockOff f mem g (by simp [at_])).symm
  have move : ViewStep p H H.room ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++
      coinBlock d c) [(a, 48)] 0 heap ((z.renewed (xs ++ e.filled c d' :: ys) z.ring).ranges v)
        out := by
    refine ⟨since.plain.view (F := []) (by simp) (two ⟨(a, 48), by simp, sizePart⟩
      ⟨f, by simp [inside], coinPart.trans whole⟩), fun x own out => outside_iff.mpr
        fun f mem => ?_, still⟩
    refine outside_iff.mp out f ?_
    rw [CacheShape.ranges_split.mem_iff] at mem
    rcases List.mem_append.mp mem with mem | mem
    · have mem : f ∈ coinBlock d' c := mem
      rw [eq] at mem
      exact List.mem_append_right _ mem
    · exact List.mem_append_left _ (subset mem)
  have low : Copy heap out v v 16 := changes_copy changes (two
    (((objectV _ (.head _)).mono sizePart).mono_right (.head (by omega)))
    (((h.cache.node_object at_).symm.mono coinPart).mono_right (.head (by omega))))
  obtain ⟨below, last⟩ := base.table (c := 0) (d := 0) h.cache cache move low
    (List.forall_mem_singleton.mpr fun g mem => (rangesOff g (by simp [mem])).symm)
    (Nat.le_refl _) (by simp [CacheShape.renewed])
  have last := last.more (F'' := (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ [] ++ G ++
    coinBlock d c) fun f mem => by
      simp only [List.mem_append, List.not_mem_nil, or_false] at mem ⊢
      tauto
  have stackS := last.stays h.stack.1 fun f mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.stack.2 f mem
    · exact (h.blockOff f mem S (by simp)).symm
  have objectS := last.stays h.object.taken fun f mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact rangesOff f mem
    · exact (h.blockOff f mem (a, 48) (by simp)).symm
  exact ⟨cache, below, h.step.trans last (List.forall_mem_singleton.mpr
    (.inl ⟨(a, 48), by simp, .refl⟩)), stackS, objectS, empty⟩

end BtcLean.Impl.ISA.RV64.Chain
