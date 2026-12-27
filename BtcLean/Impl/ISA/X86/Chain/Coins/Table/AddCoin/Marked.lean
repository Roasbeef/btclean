import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Marked
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheFlag
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Moved

/-!
# The flags and the counter of `AddCoin` on x86-64

The function sets the flags of the entry, adds the entry to the ring of the flagged entries and
adds the size of the script to the counter.

Checked claims:

* `storeMark`: the cache stands for the new set.
* `storeCount`: the function adds the size of the script to the counter.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheBelow CacheCoins CacheHolds CacheShape CoinBase
  Entry EntryCoin Since StoreFull TouchRange ViewStep cacheRoom changes_copy changes_frozen
  part_slice taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs d : Word} {coins under : UtxoSet} {s t : CacheShape} {G T : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u : Nat → Word} {f g : Flags} {m heap out : Memory}

/-- The cache stands for the new set. -/
def StoreMarked (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (fs v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (d : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H fs r u m heap ∧ u 12 = v ∧ ∃ (z : CacheShape) (xs : List Entry)
    (y : Entry) (ys : List Entry), z.entries = xs ++ y :: ys ∧
    CacheCoins z (coins.insert o c) under ∧ u 3 = y.node ∧
    StoreFull (user p) H coreAMD64CacheSlots B v s w under G c d (r 2) (r 4 - 4504#64, 4504) m z
      heap

/-- The stack and the return address stay in use, and the view stays apart from them. -/
theorem StoreSite.full (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (full : StoreFull (user p) H coreAMD64CacheSlots B v s w under G c d (r 2)
      (r 4 - 4504#64, 4504) m t heap) :
    H.Owned heap (r 4 - 4504#64) 4512 ∧ ∀ f ∈ t.ranges v ++ G, Apart f (r 4 - 4504#64, 4512) :=
  full.step.stays site.stackTaken site.belowStack

/-- The frame survives a step of the cache. -/
theorem StoreSite.frame {q : Nat → Word}
    (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (frame : StoreFrame p lib H fs r u m heap)
    (full : StoreFull (user p) H coreAMD64CacheSlots B v s w under G c d (r 2)
      (r 4 - 4504#64, 4504) m t heap)
    {t' : CacheShape}
    (step : ViewStep (user p) H (cacheRoom B v) (t.ranges v ++ G) T 0 heap (t'.ranges v ++ G) out)
    (part : ∀ q ∈ T, Apart q (r 4 - 64#64, 72)) (df : Forward q) (top : q 4 = u 4) :
    StoreFrame p lib H fs r q m out := by
  obtain ⟨taken, off⟩ := site.full full
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by
    have := site.stack.toShown
    region
  exact frame.after step.still (step.copy (taken_part taken saved) fun q mem =>
    (List.mem_append.mp mem).elim (fun mem => (off q mem).mono_right saved) (part q)) df top

/-- The byte of the new flags. -/
private theorem marked_byte {dirty fresh both : Bool} {k : Word}
    (new : k = if both then 3#64 else 1#64) (f : Word)
    (old : f = (if dirty then 1#64 else 0#64) + if fresh then 2#64 else 0#64) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 f ||| BitVec.setWidth 32 k))) =
      (if true then 1#64 else 0#64) + if fresh || both then 2#64 else 0#64 := by
  subst old new
  cases dirty <;> cases fresh <;> cases both <;> decide

set_option maxRecDepth 65536 in
/-- The machine code that sets the flags and adds the entry to the ring. -/
theorem storeMark (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreMoved p lib H B fs v coins s w under G o c d r m u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 742#64, u, f, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 810#64) fs
        (StoreMarked p lib H B fs v coins s w under G o c d r m)) := by
  obtain ⟨frame, u12, z, xs, e, ys, d', whole, beside, key, fresh, u3, u2, full⟩ := now
  obtain ⟨both, u2, bare⟩ : ∃ both : Bool, u 2 = (if both then 3#64 else 1#64) ∧
      (both = true → under.lookup o = none) := by
    rcases u2 with u2 | ⟨u2, bare⟩
    · exact ⟨false, u2, by simp⟩
    · exact ⟨true, u2, fun _ => bare⟩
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
  rw [node] at u3
  clear eq fresh bare node beside key
  have at_ : x ∈ (z.renewed (xs ++ x :: ys) z.ring).entries := by simp [CacheShape.renewed]
  obtain ⟨takenF, offF⟩ := site.full full
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by
    have := site.stack.toShown
    region
  have go (T : List (Word × Nat)) (ring : List Word) (q : Nat → Word) (g' : Flags) (mid : Memory)
      (changes : Changes T heap mid)
      (touch : ∀ q ∈ T, TouchRange v (z.renewed (xs ++ x :: ys) z.ring) x q)
      (cache' : CacheAt (user p) H v
        (z.renewed (xs ++ x.flagged true (x.fresh || both) :: ys) ring) mid)
      (dfq : Forward q) (q4 : q 4 = u 4) (q12 : q 12 = v) (q3 : q 3 = x.node) :
      Leads p lib ⟨coreAMD64AddCoinBase + 810#64, q, g', mid, fs⟩
        (Reached (coreAMD64AddCoinBase + 810#64) fs
          (StoreMarked p lib H B fs v coins s w under G o c d r m)) := by
    obtain ⟨below', next⟩ := full.below.touched full.cache rfl cache' rfl changes touch
    have none : ∀ q ∈ ([] : List (Word × Nat)), Apart q (r 4 - 64#64, 72) := fun _ mem =>
      absurd mem List.not_mem_nil
    exact reached ⟨site.frame frame full next none dfq q4, q12, _, xs,
      x.flagged true (x.fresh || both), ys, rfl, new ring, q3,
      full.after cache' below' next (by simp)
        ((site.apart _ (List.mem_append_right _ (.head _))).mono (.head (by omega)))⟩
  have entry := full.cache.entries x at_
  have own : Owned (reads p) (writes p) 8 (x.node, 120) := entry.own
  have object : Owned (reads p) (writes p) 8 (v, 456) := full.cache.object
  have flags : readLE heap (x.node + 64#64) 1 = x.flags := entry.flags
  have u4 := frame.u4
  have df := frame.df
  have code' := frame.setting.code .addCoin
  have away : Apart (v, 456) (x.node, 120) := full.cache.node_object at_
  have word (f : Word) (old : f = x.flags) := marked_byte u2 f old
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
    have ownT : Owned (reads p) (writes p) 8 (tail + 48#64, 8) := ownT
    clear entry
    x_run code' 810
    x_run code' 810
    on_goal 2 => exact ownT.write
    rw [show Lanes.apply (tail, 0#64) (v + 256#64, 0#64) Lanes.lowQ = (tail, v + 256#64) from rfl]
    dsimp only
    have inner : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap (x.node + 48#64) tail)
        (x.node + 56#64) (v + 256#64)) (v + 296#64) (x.node + 8#64)) (tail + 48#64)
        (x.node + 8#64)) (x.node + 64#64) 1 = 0#64 := by x_fact
    rw [inner]
    refine go [(x.node + 64#64, 1), (x.node + 48#64, 16), (v + 296#64, 8), (tail + 48#64, 8)]
      (z.ring ++ [x.node + 8#64]) _ _ _ ?changes ?touch (set _ ?changes' ?now ?back ?next ?low
        ?here)
      ?dfq ?q4 ?q12 ?q3
    case changes => region
    case changes' => region
    case touch =>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨.inl (part_slice (o := 64) (by omega)), .inl (part_slice (o := 48) (by omega)),
        .inr ⟨_, .head _, by region⟩, touch⟩
    case now =>
      refine Eq.trans ?_ (word 0#64 zero.symm)
      x_fact
      bv_decide
    case back => x_fact
    case next => x_fact
    case low => x_fact
    case here => x_fact
    case dfq => simpa [Forward, put] using df
    case q4 => simp only [put, ↓reduceIte, Nat.reduceEqDiff]
    case q12 => x_fact
    case q3 => x_fact
  · have some : x.flags ≠ 0#64 := by
      unfold Entry.flags
      cases one : x.dirty <;> cases two : x.fresh <;> simp_all
    have set (out : Memory) := full.cache.reflagged (dirty := true) (fresh := x.fresh || both)
      (heap := out) rfl (by cases one : x.dirty <;> cases two : x.fresh <;> simp_all) (.inl rfl)
    have byte : x.flags.setWidth 8 ≠ 0#8 := by
      unfold Entry.flags
      cases one : x.dirty <;> cases two : x.fresh <;> simp_all
    clear entry
    x_run code' 810
    rw [ite_eq_right byte]
    x_run code' 810
    have narrow : BitVec.setWidth 32 (BitVec.setWidth 8 x.flags) = BitVec.setWidth 32 x.flags := by
      unfold Entry.flags
      cases x.dirty <;> cases x.fresh <;> decide
    rw [narrow]
    refine go [(x.node + 64#64, 1)] z.ring _ _ _ ?changes ?touch (set _ ?changes' ?here) ?dfq ?q4
      ?q12 ?q3
    case changes => region
    case changes' => region
    case touch => exact List.forall_mem_singleton.mpr (.inl (part_slice (o := 64) (by omega)))
    case here =>
      refine Eq.trans ?_ (word _ rfl)
      x_fact
      bv_decide
    case dfq => simpa [Forward, put] using df
    case q4 => simp only [put, ↓reduceIte, Nat.reduceEqDiff]
    case q12 => x_fact
    case q3 => x_fact

set_option maxRecDepth 65536 in
/-- The function adds the size of the script to the counter. The proof uses only that it writes
nothing else. -/
theorem storeCount (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreMarked p lib H B fs v coins s w under G o c d r m u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 810#64, u, f, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 464#64) fs
        (StoreMarked p lib H B fs v coins s w under G o c d r m)) := by
  obtain ⟨frame, u12, z, xs, y, ys, order, means, u3, full⟩ := now
  have at_ : y ∈ z.entries := order ▸ by simp
  have own : Owned (reads p) (writes p) 8 (y.node, 120) := (full.cache.entries y at_).own
  have object : Owned (reads p) (writes p) 8 (v, 456) := full.cache.object
  have u4 := frame.u4
  have df := frame.df
  have code' := frame.setting.code .addCoin
  have finish (q : Nat → Word) (g' : Flags) (out : Memory)
      (changes : Changes [(v + 448#64, 8)] heap out) (dfq : Forward q) (q4 : q 4 = u 4)
      (q12 : q 12 = v) (q3 : q 3 = y.node) :
      Leads p lib ⟨coreAMD64AddCoinBase + 464#64, q, g', out, fs⟩
        (Reached (coreAMD64AddCoinBase + 464#64) fs
          (StoreMarked p lib H B fs v coins s w under G o c d r m)) := by
    obtain ⟨taken, -⟩ := site.full full
    have low : Part (r 4 - 4504#64, 0) (r 4 - 4504#64, 4504) := .head (Nat.zero_le _)
    have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
    have holds : CacheHolds (user p) H coreAMD64CacheSlots B v (coins.insert o c) z w under G
        heap := { full.below with cache := full.cache, means := means }
    obtain ⟨new, step⟩ := holds.counted (S := (r 4 - 4504#64, 0)) order (changes.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))
      (taken_part taken (low.trans deep)) ⟨by
        have := site.stack.write.1
        simp only at this ⊢
        omega, by simp⟩
      fun g mem => ((full.stack.2 g mem).mono_right low).symm
    have part := List.forall_mem_singleton (p := fun q => Part q (r 4 - 4504#64, 4504)).mpr low
    have none : ∀ q ∈ [(r 4 - 4504#64, 0)], Apart q (r 4 - 64#64, 72) :=
      List.forall_mem_singleton.mpr fun _ hit => absurd hit (Nat.not_lt_zero _)
    exact reached ⟨site.frame frame full step none dfq q4, q12, z, xs, y, ys, order, means, q3,
      full.after new.cache new.toCacheBelow step part
        ((site.apart _ (List.mem_append_right _ (.head _))).mono deep)⟩
  x_run code' 464
  refine leads_branch (fun _ => ?_) fun _ => ?_
  all_goals
    try x_run code' 464
    refine finish _ _ _ (by region) (by simpa [Forward, put] using df)
      (by simp only [put, ↓reduceIte, Nat.reduceEqDiff]) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
