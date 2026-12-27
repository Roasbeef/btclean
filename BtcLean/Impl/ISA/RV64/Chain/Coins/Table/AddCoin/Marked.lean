import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Moved
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCount
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheFlag
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSet
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CoinsBeside

/-!
# The flags of the entry with the new coin

The entry is dirty now, because the view below does not have its coin. It becomes fresh if the view
below has no coin for the outpoint.

Checked claims:

* `storeMark`: the machine code that sets the flags and adds the entry to the ring.
* `storeCount`: the machine code that adds the size of the script to the counter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w a : Word}
  {coins under : UtxoSet} {s t t' : CacheShape} {G T : List (Word × Nat)} {o : OutPoint}
  {S : Word × Nat} {c : Coin} {d cell : Word} {r u : Nat → Word} {m heap out : Memory}

/-- The cache stands for the new set. -/
def StoreMarked (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (cell v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (d : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H cell v r u heap ∧ ∃ (z : CacheShape) (xs : List Entry) (y : Entry)
    (ys : List Entry), z.entries = xs ++ y :: ys ∧ CacheCoins z (coins.insert o c) under ∧
    u 8 = y.node ∧ StoreFull p H coreRV64CacheSlots B v s w under G c d (r 12)
        (r 2 - 4480#64, 4480) m z heap

/-- A step from one table to another. -/
theorem StoreFull.after (h : StoreFull p H coreRV64CacheSlots B v s w under G c d a S m t heap)
    (cache : CacheAt p H v t' out) (below : CacheBelow p H coreRV64CacheSlots B v w under
      (t'.ranges v) G out)
    (step : ViewStep p H (cacheRoom B v) (t.ranges v ++ G) T 0 heap (t'.ranges v ++ G) out)
    (part : ∀ q ∈ T, Part q S) (gap : Apart S (a, 48)) :
    StoreFull p H coreRV64CacheSlots B v s w under G c d a S m t' out := by
  have copy := step.copy h.object.1 fun q mem => (List.mem_append.mp mem).elim (h.object.2 q)
    fun mem => gap.mono (part q mem)
  exact ⟨cache, below, h.step.trans step fun q mem => .inl ⟨S, by simp, part q mem⟩,
    step.stays h.stack.1 h.stack.2, step.stays h.object.1 h.object.2,
    (read_copied (copy_slice copy (o := 36) (k := 4) (by omega))).trans h.empty⟩

/-- The frame survives such a step. -/
theorem StoreFrame.after {q : Nat → Word} (frame : StoreFrame p lib H cell v r u heap)
    (full : StoreFull p H coreRV64CacheSlots B v s w under G c d a (r 2 - 4480#64, 4480) m t heap)
    (stack : Span p.writable (r 2 - 4480#64) 4480)
    (step : ViewStep p H (cacheRoom B v) (t.ranges v ++ G) T 0 heap (t'.ranges v ++ G) out)
    (part : ∀ q ∈ T, Apart q (r 2 - 128#64, 128)) (kept : Keeps storeKept q u) :
    StoreFrame p lib H cell v r q out := by
  obtain ⟨held, u9, u18, u20, u22, u23⟩ := frame
  have head : Part (r 2 - 128#64, 128) (r 2 - 4480#64, 4480) := by
    obtain ⟨wrap, -⟩ := stack
    region
  refine ⟨held.after step.still (step.copy (taken_part full.stack.1 head) fun q mem =>
    (List.mem_append.mp mem).elim (fun mem => (full.stack.2 q mem).mono_right head) (part q))
    (kept 2 (by decide)) fun i mem =>
    kept i (by revert i; decide), (kept 9 (by decide)).trans u9, (kept 18 (by decide)).trans u18,
    (kept 20 (by decide)).trans u20, (kept 22 (by decide)).trans u22,
    (kept 23 (by decide)).trans u23⟩

/-- The byte of the new flags. -/
private theorem low_byte (f : Word) :
    ((f >>> 0).setWidth 8).setWidth 64 = f &&& 255#64 := by
  bv_decide

/-- The new flags. -/
private theorem flags_or {dirty fresh both : Bool} {k : Word}
    (new : k = if both then 3#64 else 1#64) (f : Word)
    (old : f = (if dirty then 1#64 else 0#64) + if fresh then 2#64 else 0#64) :
    (f ||| k) &&& 255#64 =
      (if true then 1#64 else 0#64) + if fresh || both then 2#64 else 0#64 := by
  subst old new
  cases dirty <;> cases fresh <;> cases both <;> decide

set_option maxRecDepth 65536 in
/-- The machine code that sets the flags and adds the entry to the ring. -/
theorem storeMark (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreMoved p lib H B cell v coins s w under G o c d r m u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 310#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 352#64)
      (StoreMarked p lib H B cell v coins s w under G o c d r m)) := by
  obtain ⟨frame, z, xs, e, ys, d', whole, beside, key, fresh, u8, u14, full⟩ := now
  obtain ⟨both, u14, bare⟩ : ∃ both : Bool, u 14 = (if both then 3#64 else 1#64) ∧
      (both = true → under.lookup o = none) := by
    rcases u14 with u14 | ⟨u14, bare⟩
    · exact ⟨false, u14, by simp⟩
    · exact ⟨true, u14, fun _ => bare⟩
  obtain ⟨x, eq⟩ : ∃ x, e.filled c d' = x := ⟨_, rfl⟩
  have node : e.node = x.node := eq ▸ rfl
  have new (ring : List Word) : CacheCoins
      (z.renewed (xs ++ x.flagged true (x.fresh || both) :: ys) ring) (coins.insert o c) under := by
    subst eq
    refine beside.put rfl whole key rfl rfl (fun yes => ?_) ?_ fun a ne => ?_
    · rcases Bool.or_eq_true_iff.mp yes with yes | yes
      · exact fresh yes
      · exact bare yes
    · exact Finmap.lookup_insert _
    · exact Finmap.lookup_insert_of_ne _ ne
  rw [eq] at full
  rw [node] at u8
  clear eq fresh bare node beside key
  have at_ : x ∈ (z.renewed (xs ++ x :: ys) z.ring).entries := by simp [CacheShape.renewed]
  have go (T : List (Word × Nat)) (ring : List Word) (q : Nat → Word) (mid : Memory)
      (changes : Changes T heap mid)
      (touch : ∀ q ∈ T, TouchRange v (z.renewed (xs ++ x :: ys) z.ring) x q)
      (cache' : CacheAt p H v (z.renewed (xs ++ x.flagged true (x.fresh || both) :: ys) ring) mid)
      (kept : Keeps storeKept q u) :
      Leads p lib ⟨coreRV64AddCoinBase + 352#64, q, mid⟩ (Reached (coreRV64AddCoinBase + 352#64)
        (StoreMarked p lib H B cell v coins s w under G o c d r m)) := by
    obtain ⟨below', next⟩ := full.below.touched full.cache rfl cache' rfl changes touch
    exact reached ⟨frame.after full site.stack.write next (by simp) kept, _, xs,
      x.flagged true (x.fresh || both), ys, rfl, new ring, (kept 8 (by decide)).trans u8,
      full.after cache' below' next (by simp)
        (site.apart _ (by simp))⟩
  have entry := full.cache.entries x at_
  have own := entry.own
  have object := full.cache.object
  have flags : readLE heap (x.node + 64#64) 1 = x.flags := entry.flags
  have u18 := frame.u18
  have code' := frame.held.setting.code .addCoin
  have away : Apart (v, 456) (x.node, 120) := full.cache.node_object at_
  have word (f : Word) (old : f = x.flags) := flags_or u14 f old
  by_cases plain : x.dirty = false ∧ x.fresh = false
  · have zero : x.flags = 0#64 := by simp [Entry.flags, plain]
    have set (out : Memory) := full.cache.flagged (dirty := true) (fresh := x.fresh || both)
      (heap := out) rfl plain (.inl rfl)
    have facts := full.cache.tail rfl plain
    have touch : TouchRange v (z.renewed (xs ++ x :: ys) z.ring) x
        (z.ring.getLastD (v + 256#64) + 48#64, 8) :=
      .inr ⟨_, CacheShape.tail_mem z v, by region⟩
    dsimp only [CacheShape.renewed] at set facts
    revert set facts touch
    generalize z.ring.getLastD (v + 256#64) = tail
    rintro set ⟨low, ownT, gapT, gapV⟩ touch
    rw [zero] at flags
    clear full entry frame site
    rv_run code' 352
    rv_run code' 352
    refine go [(x.node + 64#64, 1), (x.node + 48#64, 16), (v + 296#64, 8), (tail + 48#64, 8)]
      (z.ring ++ [x.node + 8#64]) _ _ ?_ ?_ (set _ ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · rv_fact
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨.inl (part_slice (o := 64) (by omega)), .inl (part_slice (o := 48) (by omega)),
        .inr ⟨_, .head _, by region⟩, touch⟩
    · rv_fact
    · refine Eq.trans ?_ (word 0#64 zero.symm)
      rv_fact
      rw [BitVec.zero_or]
      exact low_byte _
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_keeps
  · have some : x.flags ≠ 0#64 := by
      unfold Entry.flags
      cases one : x.dirty <;> cases two : x.fresh <;> simp_all
    have set (out : Memory) := full.cache.reflagged (dirty := true) (fresh := x.fresh || both)
      (heap := out) rfl (by cases one : x.dirty <;> cases two : x.fresh <;> simp_all) (.inl rfl)
    clear full entry frame site
    rv_run code' 352
    rw [ite_eq_right some]
    rv_run code' 352
    refine go [(x.node + 64#64, 1)] z.ring _ _ ?_ ?_ (set _ ?_ ?_) ?_
    · rv_fact
    · exact List.forall_mem_singleton.mpr (.inl (part_slice (o := 64) (by omega)))
    · rv_fact
    · refine Eq.trans ?_ (word _ rfl)
      rv_fact
      exact low_byte _
    · rv_keeps

set_option maxRecDepth 65536 in
/-- The machine code changes the counter. -/
private theorem countCode {x : Word} (setting : CoinSetting p lib H cell heap) (u8 : u 8 = x)
    (u18 : u 18 = v) (own : Shown p.readable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (v, 456)) (gap : Apart (v, 456) (x, 120)) :
    Leads p lib ⟨coreRV64AddCoinBase + 352#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 390#64)
      fun q out => Changes [(v + 448#64, 8)] heap out ∧ Keeps storeKept q u) := by
  have code' := setting.code .addCoin
  clear setting
  have finish (q : Nat → Word) (kept : Keeps storeKept q u) :
      Leads p lib ⟨coreRV64AddCoinBase + 368#64, q, heap⟩ (Reached (coreRV64AddCoinBase + 390#64)
        fun q out => Changes [(v + 448#64, 8)] heap out ∧ Keeps storeKept q u) := by
    have q8 := (kept 8 (by decide)).trans u8
    have q18 := (kept 18 (by decide)).trans u18
    clear u8 u18
    refine Leads.mono (post := Reached (coreRV64AddCoinBase + 390#64) fun w out =>
      Changes [(v + 448#64, 8)] heap out ∧ Keeps storeKept w q) ?_ fun t hold => ⟨hold.1,
        hold.2.1, fun i mem => (hold.2.2 i mem).trans (kept i mem)⟩
    clear kept
    rv_run code' 390
    exact reached ⟨by rv_fact, by rv_keeps⟩
  clear u18
  rv_run code' 368 626
  refine leads_branch (fun _ => finish _ (by rv_keeps)) fun _ => ?_
  rv_run code' 368 626
  refine leads_branch (fun _ => finish _ (by rv_keeps)) fun _ => ?_
  rv_run code' 368
  exact finish _ (by rv_keeps)

/-- The function adds the size of the script to the counter. The proof uses only that it writes
nothing else. -/
theorem storeCount (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreMarked p lib H B cell v coins s w under G o c d r m u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 352#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 390#64)
      (StoreMarked p lib H B cell v coins s w under G o c d r m)) := by
  obtain ⟨frame, z, xs, y, ys, order, means, u8, full⟩ := now
  have at_ : y ∈ z.entries := order ▸ by simp
  refine (countCode frame.held.setting u8 frame.u18 (full.cache.entries y at_).own.toShown
    full.cache.object (full.cache.node_object at_)).bind fun t hold => ?_
  obtain ⟨at_, changes, kept⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ changes kept
  subst at_
  have low : Part (r 2 - 4480#64, 0) (r 2 - 4480#64, 4480) := .head (Nat.zero_le _)
  have holds : CacheHolds p H coreRV64CacheSlots B v (coins.insert o c) z w under G heap :=
    { full.below with cache := full.cache, means := means }
  obtain ⟨new, step⟩ := holds.counted (S := (r 2 - 4480#64, 0)) order (changes.parts
      (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))
    (taken_part full.stack.1 low) ⟨by have := site.stack.write.1; omega, by simp⟩
    fun f mem => ((full.stack.2 f mem).mono_right low).symm
  have part := List.forall_mem_singleton (p := fun q => Part q (r 2 - 4480#64, 4480)).mpr low
  exact reached ⟨frame.after full site.stack.write step (List.forall_mem_singleton.mpr
    fun _ hit => absurd hit (Nat.not_lt_zero _)) kept, z, xs, y, ys, order, means,
    (kept 8 (by decide)).trans u8,
    full.after new.cache new.toCacheBelow step part (site.apart _ (by simp))⟩

end BtcLean.Impl.ISA.RV64.Chain
