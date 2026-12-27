import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Entry
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSet

/-!
# The entry while its coin changes

The function writes the new coin to the object of the entry. In this phase the entry has no coin.
A block of the old script belongs to the function until it is free.

Checked claims:

* `StoreEntry.lend`: the state before the first write.
* `StoreLent.touched`: a write to the coin object.
* `StoreLent.released`: the state after the function has freed the old script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The cache at `v` has the shape `t`. The coin object of one entry is in the hands of the
function. The blocks `E` do not belong to the cache any more. The caller has the coin `c`, whose
script is at `d`, in the object at `a`. The function has used the stack `S`. -/
structure StoreLent (p : Permissions) (H : Heap (Data p))
    (slots : Word × Word) (B : CoinBase p H) (v : Word)
    (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat)) (c : Coin) (d a : Word)
    (S : Word × Nat) (m : Memory) (t : CacheShape) (E : List (Word × Nat)) (heap : Memory) :
    Prop where
  /-- The table. -/
  cache : CacheAt p H v t heap
  /-- The view below. -/
  below : CacheBelow p H slots B v w under (t.ranges v ++ E) G heap
  /-- What has changed. -/
  step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G ++ coinBlock d c) [S, (a, 48)] 7 m
    (t.ranges v ++ E ++ G ++ coinBlock d c) heap
  /-- The coin of the caller. -/
  object : TempCoin p H a c d heap
  /-- Its object is apart from the view and from the stack. -/
  objectOff : ∀ q ∈ t.ranges v ++ E ++ G ++ [S], Apart q (a, 48)
  /-- So is its script. -/
  blockOff : ∀ b ∈ coinBlock d c, ∀ q ∈ t.ranges v ++ E ++ G ++ [S, (a, 48)], Apart q b
  /-- The stack is in use, and it is apart from the view. -/
  stack : H.Owned heap S.1 S.2 ∧ ∀ f ∈ t.ranges v ++ E ++ G, Apart f S
  /-- The old blocks are in use, and they are apart from the cache. -/
  old : ∀ b ∈ E, H.block heap b.1 b.2 ∧ ∀ f ∈ t.ranges v, Apart f b

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)}
  {B : CoinBase p H} {v w a d : Word}
  {coins under : UtxoSet} {s z t : CacheShape} {G E : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {S q : Word × Nat} {xs ys : List Entry} {e : Entry} {m heap out : Memory}

/-- A step to fewer ranges. -/
theorem ViewStep.fewer {R : Memory → Nat → Prop} {F F' F'' T : List (Word × Nat)} {k : Nat}
    (h : ViewStep p H R F T k m F' heap) (sub : ∀ f ∈ F'', f ∈ F') :
    ViewStep p H R F T k m F'' heap :=
  { h with spread := fun x own out => outside_iff.mpr fun f mem =>
      outside_iff.mp (h.spread x own out) f (sub f mem) }

/-- The block of the script of an entry is a block of the allocator. -/
theorem CacheAt.script_live (h : CacheAt p H v s m) (mem : e ∈ s.entries) {b : Word × Nat}
    (inside : b ∈ e.blocks) : H.block m b.1 b.2 := by
  obtain ⟨coin, some, long, rfl⟩ := Entry.block_mem inside
  have at_ := (h.entries e mem).coin
  unfold EntryCoin at at_
  rw [some] at at_
  rcases at_.script.place with ⟨short, -⟩ | ⟨-, -, -, live⟩
  · omega
  · exact live

/-- The function takes the coin object of the entry `e`. -/
theorem StoreEntry.lend (h : StoreEntry p H slots B v coins s w under G o S m z xs e ys heap)
    (object : TempCoin p H a c d m) (taken : H.Owned m S.1 S.2)
    (off : ∀ f ∈ s.ranges v ++ G, Apart f S)
    (apart : ∀ q ∈ s.ranges v ++ G ++ [S], Apart q (a, 48))
    (block : ∀ b ∈ coinBlock d c, ∀ q ∈ s.ranges v ++ G ++ [S, (a, 48)], Apart q b) :
    StoreLent p H slots B v s w under G c d a S m (z.renewed (xs ++ e.lend :: ys) z.ring) e.blocks
      heap := by
  have at_ : e ∈ z.entries := h.order ▸ by simp
  have cache := h.cache.swapped_here (y := e.lend) h.order rfl rfl rfl rfl (.inl rfl) (by
    simp [Entry.blocks])
  have same : z.ranges v = (z.renewed (xs ++ e :: ys) z.ring).ranges v := by
    rw [← h.order]
    rfl
  have split (f : Word × Nat) : f ∈ z.ranges v ↔ f ∈ e.blocks ∨
      f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v := by
    rw [same, CacheShape.ranges_split.mem_iff, CacheShape.ranges_split.mem_iff]
    simp [Entry.blocks]
  have back {f : Word × Nat} (mem : f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++
      e.blocks) : f ∈ z.ranges v := (split f).mpr (List.mem_append.mp mem).symm
  have objectS := h.step.stays object.taken fun f mem => apart f (List.mem_append_left _ mem)
  have stackS := h.step.stays taken off
  have view {f : Word × Nat} (mem : f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++
      e.blocks ++ G) : f ∈ z.ranges v ++ G := by
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (back mem)
    · exact List.mem_append_right _ mem
  have parts : ∀ q ∈ [S], ∃ r ∈ [S, (a, 48)], Part q r :=
    List.forall_mem_singleton.mpr ⟨S, .head _, .refl⟩
  have moved := object.through h.step.through apart fun b mem q inside => block b mem q (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inside ⊢
    tauto)
  have blockS := fun b mem => h.step.spread.apart (object.block_taken b mem) fun f inside =>
    block b mem f (List.mem_append_left _ inside)
  refine ⟨cache, ⟨h.below.below, h.below.base, fun f mem g inside =>
    h.below.apart f (back mem) g inside, h.below.virtual⟩, ?_, moved, fun q mem => ?_,
    fun b mem q inside => ?_, ⟨stackS.1, fun f mem => stackS.2 f (view mem)⟩, fun b mem =>
      ⟨h.cache.script_live at_ mem, fun f inside => ?_⟩⟩
  · refine ((h.step.parts parts).wider (G := coinBlock d c)).fewer fun f mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (view mem)
    · exact List.mem_append_right _ mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact objectS.2 q (view mem)
    · exact apart q (List.mem_append_right _ mem)
  · rcases List.mem_append.mp inside with inside | inside
    · exact blockS b mem q (view inside)
    · exact block b mem q (List.mem_append_right _ inside)
  · rw [CacheShape.ranges_split.mem_iff] at inside
    exact h.cache.blocks_off h.order b mem f (by simpa [Entry.blocks] using inside)

/-- The state after a step that keeps the shape of the cache. -/
theorem StoreLent.after {E' T : List (Word × Nat)}
    (h : StoreLent p H slots B v s w under G c d a S m t E heap) (cache : CacheAt p H v t out)
    (step : ViewStep p H H.room (t.ranges v ++ E) T 0 heap (t.ranges v ++ E') out)
    (part : ∀ q ∈ T, Part q S) (low : Copy heap out v v 16) (sub : ∀ b ∈ E', b ∈ E)
    (live : ∀ b ∈ E', H.block out b.1 b.2) :
    StoreLent p H slots B v s w under G c d a S m t E' out := by
  obtain ⟨below, whole⟩ := h.below.table (c := 0) (d := 0) h.cache cache step low
    (fun q mem g inside => ((h.stack.2 g (List.mem_append_right _ inside)).mono_right
      (part q mem)).symm) (Nat.le_refl _) (Nat.le_refl _)
  have objectA : ∀ q ∈ t.ranges v ++ E ++ G ++ T, Apart q (a, 48) := fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.objectOff q (List.mem_append_left _ mem)
    · exact (h.objectOff S (List.mem_append_right _ (.head _))).mono (part q mem)
  have blockA : ∀ b ∈ coinBlock d c, ∀ q ∈ t.ranges v ++ E ++ G ++ T, Apart q b :=
    fun b inside q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact h.blockOff b inside q (List.mem_append_left _ mem)
      · exact (h.blockOff b inside S (List.mem_append_right _ (.head _))).mono (part q mem)
  have objectS := whole.stays h.object.taken fun f mem => objectA f (List.mem_append_left _ mem)
  refine ⟨cache, below, h.step.trans whole.wider fun q mem => .inl ⟨S, by simp, part q mem⟩,
    h.object.through whole.through objectA blockA, fun q mem => ?_, fun b inside q mem => ?_,
    whole.stays h.stack.1 h.stack.2, fun b mem => ⟨live b mem, (h.old b (sub b mem)).2⟩⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact objectS.2 q mem
    · exact h.objectOff q (List.mem_append_right _ mem)
  · rcases List.mem_append.mp mem with mem | mem
    · exact whole.spread.apart (h.object.block_taken b inside) (fun f at_ =>
        blockA b inside f (List.mem_append_left _ at_)) q mem
    · exact h.blockOff b inside q (List.mem_append_right _ mem)

/-- A write to the coin object that the function has taken. -/
theorem StoreLent.touched (h : StoreLent p H slots B v s w under G c d a S m
      (z.renewed (xs ++ e.lend :: ys) z.ring) E heap)
    (changes : Changes [(e.node + 72#64, 48)] heap out) :
    StoreLent p H slots B v s w under G c d a S m (z.renewed (xs ++ e.lend :: ys) z.ring)
      E out := by
  have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
    simp [CacheShape.renewed]
  have entry := h.cache.entries _ at_
  have coinPart : Part (e.node + 72#64, 48) e.range := part_slice (o := 72) (by omega)
  have taken : ∀ q ∈ [(e.node + 72#64, 48)], H.Owned heap q.1 q.2 :=
    List.forall_mem_singleton.mpr (taken_part entry.taken coinPart)
  have since := Since.changes (H := H) changes taken
  obtain ⟨-, block, -⟩ := Heap.same changes taken
  have cache := h.cache.swapped (F := []) (y := e.lend) rfl since.plain (by simp)
    (List.forall_mem_singleton.mpr (.inr (.inr (.inr .refl)))) rfl rfl rfl rfl (.inl rfl) (by
      simp [Entry.blocks])
  obtain ⟨f, inside, whole⟩ := h.cache.cell_inside (CacheShape.range_mem at_)
  refine h.after (T := []) cache ⟨since.plain.view (F := []) (by simp)
    (List.forall_mem_singleton.mpr ⟨f, ?_, coinPart.trans whole⟩), .refl, changes_frozen changes
      (List.forall_mem_singleton.mpr (entry.own.write.field 72 48 (by omega)))⟩ (by simp)
    (changes_copy changes (List.forall_mem_singleton.mpr ?_)) (fun _ mem => mem) fun b mem =>
      block ▸ (h.old b mem).1
  · simp [inside]
  · exact ((h.cache.node_object at_).symm.mono coinPart).mono_right (.head (by omega))

/-- The function has freed the block of the old script. -/
theorem StoreLent.released {S' b : Word × Nat}
    (h : StoreLent p H slots B v s w under G c d a S m t [b] heap)
    (since : Since H [b] [S'] 0 heap out) (same : Frozen p heap out) (part : Part S' S)
    (some : 0 < b.2) :
    StoreLent p H slots B v s w under G c d a S m t [] out := by
  have plain : Through H H.room [b] [S'] 0 heap out := since.through
    (List.forall_mem_singleton.mpr ⟨b, .head _, .refl⟩) (List.forall_mem_singleton.mpr some)
    since.room
  have stackOff : ∀ f ∈ t.ranges v, Apart S' f := fun f mem =>
    ((h.stack.2 f (by simp [mem])).mono_right part).symm
  have blockOff := (h.old b (.head _)).2
  have off : ∀ q ∈ [b] ++ [S'], ∀ f ∈ t.ranges v, Apart q f := by
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact ⟨fun f mem => (blockOff f mem).symm, stackOff⟩
  refine h.after (T := [S']) (h.cache.through plain off) ⟨plain.view ?_ ?_, ?_, same⟩
    (List.forall_mem_singleton.mpr part) ?_ (by simp) (by simp)
  · exact List.forall_mem_singleton.mpr ⟨b, by simp, .refl⟩
  · exact List.forall_mem_singleton.mpr ⟨S', by simp, .refl⟩
  · exact fun x own out => outside_iff.mpr fun f mem => outside_iff.mp out f (by
      rw [List.append_nil] at mem
      exact List.mem_append_left _ mem)
  · exact plain.copy (taken_part h.cache.taken (.head (by omega))) fun q mem =>
      (off q mem _ (.head _)).mono_right (.head (by omega))

end BtcLean.Impl.ISA.RV64.Chain
