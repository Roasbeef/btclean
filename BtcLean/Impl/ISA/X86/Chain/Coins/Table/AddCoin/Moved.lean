import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Filled
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.OldScript
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Copied
import BtcLean.Impl.ISA.X86.Chain.Leaves
import BtcLean.Impl.ISA.X86.Chain.MallocCalls

/-!
# The move of the coin into the cache on x86-64

Checked claims:

* `storeNew`: the entry has no coin, because the caller does not allow that a coin is replaced.
* `storeOver`: the entry can have a coin. The function frees the script of this coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheHolds CacheShape CoinBase
  CoinStored CoinsBeside Entry EntryCoin Since StoreEntry StoreFull StoreLent ViewStep
  changes_copy changes_frozen coinBlock copy_head copy_slice copy_trans keeps_copy part_slice
  spentValue taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w x fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- The entry has the coin of the caller. RDX has the new flags. -/
def StoreMoved (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (fs v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (d : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H fs r u m heap ∧ u 12 = v ∧ ∃ (z : CacheShape) (xs : List Entry) (e : Entry)
    (ys : List Entry) (d' : Word), z.extra = [] ∧ CoinsBeside (xs ++ ys) coins under o ∧
    e.key = o ∧ (e.fresh = true → under.lookup o = none) ∧ u 3 = e.node ∧
    (u 2 = 1#64 ∨ u 2 = 3#64 ∧ under.lookup o = none) ∧
    StoreFull (user p) H coreAMD64CacheSlots B v s w under G c d (r 2) (r 4 - 4504#64, 4504) m
      (z.renewed (xs ++ e.filled c d' :: ys) z.ring) heap

/-- The frame after a step that changes only the entry and the object of the caller. -/
theorem StoreFrame.stored {q : Nat → Word} {a : Word} {out : Memory}
    (frame : StoreFrame p lib H fs r u m heap)
    (object : Owned (reads p) (writes p) 8 (a, 48))
    (own : Owned (reads p) (writes p) 8 (x, 120))
    (one : Apart (r 4 - 4504#64, 4512) (a, 48)) (two : Apart (r 4 - 4504#64, 4512) (x, 120))
    (changes : Changes [(a, 48), (x, 120)] heap out) (df : Forward q) (top : q 4 = u 4)
    (stack : Owned (reads p) (writes p) 16
    (r 4 - 4504#64, 4504)) : StoreFrame p lib H fs r q m out := by
  have still : Frozen (user p) heap out := changes_frozen (p := user p) changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩)
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by
    have := stack.toShown
    region
  refine frame.after still (changes_copy changes ?_) df top
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(one.mono saved).symm, (two.mono saved).symm⟩

/-- The view and the block of the script are apart from the stack and the return address. -/
theorem StoreSite.belowStack (site : StoreSite p lib H B v coins s w under G o c d fs r m) :
    ∀ f ∈ s.ranges v ++ G ++ coinBlock d c, Apart f (r 4 - 4504#64, 4512) := fun f mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact site.off f mem
  · exact (site.block f mem _ (List.mem_append_right _ (.head _))).symm

/-- The facts about the entry and about the caller's coin that both cases need. -/
theorem StoreSite.lend {z : CacheShape} {xs ys : List Entry} {e : Entry}
    (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (entry : StoreEntry (user p) H coreAMD64CacheSlots B v coins s w under G o
      (r 4 - 4504#64, 4504) m z xs e ys heap) :
    StoreLent (user p) H coreAMD64CacheSlots B v s w under G c d (r 2) (r 4 - 4504#64, 4504) m
        (z.renewed (xs ++ e.lend :: ys) z.ring) e.blocks heap ∧
      Owned (reads p) (writes p) 8 (e.node, 120) ∧
      Apart (r 4 - 4504#64, 4504) (e.node, 120) ∧ Apart (r 2, 48) (e.node, 120) := by
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  have narrow (q : Word × Nat)
      (all : ∀ f ∈ s.ranges v ++ G ++ [(r 4 - 4504#64, 4512)], Apart f q) :
      ∀ f ∈ s.ranges v ++ G ++ [(r 4 - 4504#64, 4504)], Apart f q := by
    intro f mem
    rcases List.mem_append.mp mem with mem | mem
    · exact all f (List.mem_append_left _ mem)
    · rw [List.mem_singleton.mp mem]
      exact (all _ (List.mem_append_right _ (.head _))).mono deep
  have lent := entry.lend site.object (taken_part site.stackTaken deep)
    (fun f mem => (site.off f mem).mono_right deep) (narrow _ site.apart) (fun b inside q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.block b inside q (List.mem_append_left _ mem)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact (site.block b inside _ (List.mem_append_right _ (.head _))).mono deep
        · exact site.block b inside q (List.mem_append_right _ (.tail _ mem)))
  have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
    simp [CacheShape.renewed]
  exact ⟨lent, (lent.cache.entries _ at_).own,
    lent.cache.node_off (e := e.lend) at_ fun f mem => (lent.stack.2 f (by simp [mem])).symm,
    lent.cache.node_off (e := e.lend) at_ fun f mem => (lent.objectOff f (by simp [mem])).symm⟩

/-- The copy completes the move. -/
theorem StoreEntry.movedCopy {z : CacheShape} {xs ys : List Entry} {e : Entry} {q : Nat → Word}
    {mid out : Memory}
    (entry : StoreEntry (user p) H coreAMD64CacheSlots B v coins s w under G o
      (r 4 - 4504#64, 4504) m z xs e ys heap)
    (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (lent : StoreLent (user p) H coreAMD64CacheSlots B v s w under G c d (r 2)
      (r 4 - 4504#64, 4504) m (z.renewed (xs ++ e.lend :: ys) z.ring) [] mid)
    (frame : StoreFrame p lib H fs r u m mid) (stored : CoinStored (r 2) e.node mid out)
    (u3 : u 3 = e.node) (u12 : u 12 = v) (df : Forward q) (kept : Keeps [3, 4, 12] q u)
    (flags : q 2 = 1#64 ∨ q 2 = 3#64 ∧ under.lookup o = none) :
    StoreMoved p lib H B fs v coins s w under G o c d r m q out := by
  obtain ⟨-, own, offS, -⟩ := site.lend entry
  obtain ⟨d', -, full⟩ := lent.filled stored.changes stored.copy stored.origin stored.size
  have changes : Changes [(r 2, 48), (e.node, 120)] mid out := stored.changes.parts (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨_, .head _, part_slice (o := 36) (by omega)⟩,
      ⟨_, .tail _ (.head _), part_slice (o := 72) (by omega)⟩⟩)
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  have stackOff := (lent.step.stays site.stackTaken site.belowStack).2
  have entryOff : Apart (r 4 - 4504#64, 4512) (e.node, 120) := by
    have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
      simp [CacheShape.renewed]
    exact lent.cache.node_off (e := e.lend) at_ fun f mem => (stackOff f (by simp [mem])).symm
  have after := frame.stored (q := q) site.object.object own
    (site.apart _ (List.mem_append_right _ (.head _))) entryOff changes df (kept 4 (by decide))
    site.stack
  exact ⟨after, (kept 12 (by decide)).trans u12, z, xs, e, ys, d', entry.whole, entry.beside,
    entry.key, entry.fresh, (kept 3 (by decide)).trans u3, flags, full⟩

set_option maxRecDepth 65536 in
/-- The entry has no coin. -/
theorem storeNew (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreReady p lib H B fs v coins s w under G o r m u heap)
    (none : coins.lookup o = none) :
    Leads p lib ⟨coreAMD64AddCoinBase + 619#64, u, f, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 742#64) fs
        (StoreMoved p lib H B fs v coins s w under G o c d r m)) := by
  obtain ⟨frame, u12, u5, z, xs, e, ys, u3, entry⟩ := now
  obtain ⟨lent, own, offS, offO⟩ := site.lend entry
  obtain ⟨gone, clean⟩ := entry.spent none
  have object : Owned (reads p) (writes p) 8 (r 2, 48) := site.object.object
  have slot := entry.cache.entries e (entry.order ▸ by simp)
  have spent := slot.coin
  unfold EntryCoin at spent
  rw [gone] at spent
  obtain ⟨value, size⟩ := spent.resolve_left (by simp [entry.settled])
  rw [BitVec.add_assoc] at size
  change readLE heap (e.node + 108#64) 4 = 0#64 at size
  have flags : readLE heap (e.node + 64#64) 1 = e.flags := slot.flags
  rw [show e.blocks = [] by rw [Entry.blocks, gone]] at lent
  have u4 := frame.u4
  have df := frame.df
  have code' := frame.setting.code .addCoin
  have value' : readLE heap (e.node + 72#64) 8 = 18446744073709551615#64 := value
  have aRead : RV64.Span (reads p) (r 2) 8 := by
    have := object.toShown
    exact Shown.read (by region : Shown (reads p) 8 (r 2, 8))
  x_run code' 661
  x_run code' 661
  have push : Changes [(e.node + 72#64, 8)] heap
      (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) := by region
  have amount : readLE (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) (e.node + 72#64) 8 =
      readLE (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) (r 2) 8 := by x_fact
  generalize storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8) = mid at push amount code' ⊢
  have parts : Changes [(e.node + 72#64, 48)] heap mid :=
    push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have lent' := lent.touched parts
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  have frame' : StoreFrame p lib H fs r u m mid := by
    refine frame.after still (changes_copy push (List.forall_mem_singleton.mpr ?_)) df rfl
    have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by
      have := site.stack.toShown
      region
    have stackOff := (lent.step.stays site.stackTaken site.belowStack).2
    have entryOff : Apart (r 4 - 4504#64, 4512) (e.node, 120) := by
      have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
        simp [CacheShape.renewed]
      exact lent.cache.node_off (e := e.lend) at_ fun f mem => (stackOff f (by simp [mem])).symm
    exact (entryOff.mono saved).symm.mono (part_slice (o := 72) (by omega))
  have code2 := frame'.setting.code .addCoin
  refine (storeCopyNew (a := r 2) (x := e.node) frame'.setting (by x_fact) (by x_fact) own object
    offO amount).bind fun t hold => ?_
  obtain ⟨at_, fsb, stored, q2, same⟩ := hold
  obtain ⟨_, q, g'', out, seg⟩ := t
  change seg = fs at fsb
  subst at_ fsb
  have back : Keeps [3, 4, 12] q u := fun i mem => by
    refine (same i (by
      revert mem
      simp only [copyKept, List.mem_cons, List.not_mem_nil, or_false]
      omega)).trans ?_
    obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 12 := by simpa using mem
    all_goals rfl
  have dfq : Forward q := by
    have kept : q 48 = u 48 := (same 48 (by decide)).trans rfl
    simpa only [Forward, kept] using df
  refine reached (StoreEntry.movedCopy entry site lent' frame' stored u3 u12 dfq back ?_)
  cases dirty : e.dirty with
  | true =>
    refine .inl (q2.trans (ite_eq_left ?_))
    simp only [put, ↓reduceIte, ite_eq_right (by decide : ¬(14 : Nat) = 0)]
    unfold Entry.flags
    rw [dirty]
    cases e.fresh <;> decide
  | false =>
    refine .inr ⟨q2.trans (ite_eq_right ?_), clean dirty⟩
    simp only [put, ↓reduceIte, ite_eq_right (by decide : ¬(14 : Nat) = 0)]
    unfold Entry.flags
    rw [dirty]
    cases e.fresh <;> decide

set_option maxRecDepth 65536 in
/-- The entry can have a coin. -/
theorem storeOver (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreReady p lib H B fs v coins s w under G o r m u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 325#64, u, f, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 742#64) fs
        (StoreMoved p lib H B fs v coins s w under G o c d r m)) := by
  obtain ⟨frame, u12, u5, z, xs, e, ys, u3, entry⟩ := now
  obtain ⟨lent, own, offS, offO⟩ := site.lend entry
  have object : Owned (reads p) (writes p) 8 (r 2, 48) := site.object.object
  have slot := entry.cache.entries e (entry.order ▸ by simp)
  have stack := site.stack
  have script := slot.script entry.settled (a := r 4 - 4504#64) (by
      have := stack.write.1
      simp only at this
      omega) fun b mem => ((lent.stack).2 b (by simp [mem])).symm.mono
        (.head (show 4480 ≤ 4504 by omega))
  have u4 := frame.u4
  have df := frame.df
  have host := frame.setting.host
  have code' := frame.setting.code .addCoin
  have aRead : RV64.Span (reads p) (r 2) 8 := by
    have := object.toShown
    exact Shown.read (by region : Shown (reads p) 8 (r 2, 8))
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by
    have := stack.toShown
    region
  have below := site.belowStack
  have stackOff := (lent.step.stays site.stackTaken below).2
  have entryOff : Apart (r 4 - 4504#64, 4512) (e.node, 120) := by
    have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
      simp [CacheShape.renewed]
    exact lent.cache.node_off (e := e.lend) at_ fun f mem => (stackOff f (by simp [mem])).symm
  x_run code' 343 976
  have push : Changes [(e.node + 72#64, 8)] heap
      (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) := by region
  have amount : readLE (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) (e.node + 72#64) 8 =
      readLE (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) (r 2) 8 := by x_fact
  have size : readLE (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) (e.node + 108#64) 4 =
      readLE heap (e.node + 108#64) 4 := by x_fact
  have pointer : readLE (storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8)) (e.node + 80#64) 8 =
      readLE heap (e.node + 80#64) 8 := by x_fact
  generalize storeLE 8 heap (e.node + 72#64) (readLE heap (r 2) 8) = mid
    at push amount size pointer code' ⊢
  have parts : Changes [(e.node + 72#64, 48)] heap mid :=
    push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have lent' := lent.touched parts
  have takenM := (lent'.step.stays site.stackTaken below).1
  have frame' : StoreFrame p lib H fs r u m mid :=
    frame.after still (changes_copy push (List.forall_mem_singleton.mpr
      ((entryOff.mono saved).symm.mono (part_slice (o := 72) (by omega))))) df rfl
  have sext : (RV64.Chain.scriptSize heap e.node).toNat =
      (BitVec.setWidth 32 (readLE heap (e.node + 108#64) 4)).toNat +
        if (BitVec.setWidth 32 (readLE heap (e.node + 108#64) 4)).msb then 2 ^ 64 - 2 ^ 32
        else 0 := by
    have wide := (BitVec.setWidth 32 (readLE heap (e.node + 108#64) 4)).isLt
    rw [RV64.Chain.scriptSize, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans wide (by decide))]
  refine leads_branch (fun large => ?_) fun small => ?_
  · have long : 28 < (RV64.Chain.scriptSize heap e.node).toNat := by omega
    obtain ⟨-, n, some', blocks, -⟩ := script.resolve_left fun h => h.1 long
    rw [blocks] at lent'
    have block := (lent'.old _ (.head _)).1
    have blockOff : Apart (readLE heap (e.node + 80#64) 8, n) (r 4 - 4504#64, 4512) :=
      (stackOff _ (by simp [blocks])).symm.symm
    have live := host.live (a := r 2) (by have := object.toShown; region)
    have frame2 := frame'.setting.code .addCoin
    have q4 := frame'.u4
    x_run frame2
    have push2 : Changes [(r 4 - 144#64, 8)] mid
        (storeLE 8 mid (r 4 + 18446744073709551472#64) 6947900#64) := by region
    have ret : readLE (storeLE 8 mid (r 4 + 18446744073709551472#64) 6947900#64)
        (r 4 - 144#64) 8 = 6947900#64 := by x_fact
    generalize storeLE 8 mid (r 4 + 18446744073709551472#64) 6947900#64 = mid2
      at push2 ret ⊢
    have down : r 4 + 18446744073709551472#64 = r 4 - 144#64 := by bv_omega
    rw [down]
    have still2 : Frozen (user p) mid mid2 := changes_frozen (p := user p) push2
      (by simpa using by region)
    obtain ⟨-, block2, -⟩ := Heap.same push2 (List.forall_mem_singleton.mpr (taken_part takenM
      (show Part (r 4 - 144#64, 8) (r 4 - 4504#64, 4512) by region)))
    refine leads_handed (leads_free (H := H) (n := n) frame'.setting.heaps ?link ?df ?stack ?top
      ?block) host.keep ?_
    case link =>
      simp only [↓readPut]
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => simpa [Forward, put] using df
    case stack => simp only [↓readPut]; region
    case top => simp only [↓readPut]; region
    case block =>
      simp only [↓readPut]
      rw [block2]
      exact block
    intro q g1 out top1 kept df1 keeps release same1
    simp only [↓readPut] at top1 release ⊢
    rw [ret]
    have q3 : q 3 = e.node := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
    have q4' : q 4 = r 4 - 136#64 := by rw [top1]; bv_omega
    have q12 : q 12 = v := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
    have q5 : q 5 = r 2 := (kept 5 (by decide)).trans (by simp only [↓readPut]; try exact u5)
    have q14 : q 14 = 0#64 := (kept 14 (by decide)).trans (by simp only [↓readPut])
    have low : Part (r 4 - 4240#64, 4104) (r 4 - 4504#64, 4504) := by
      have := stack.toShown
      region
    have all : H.Release [(r 4 - 4240#64, 4104)] mid out (readLE heap (e.node + 80#64) 8) n :=
      release_before (S := (r 4 - 4240#64, 4104))
        (taken_part takenM (low.trans deep))
        (push2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) release
        (List.forall_mem_singleton.mpr (by
          rw [show r 4 - 144#64 - 4096#64 = r 4 - 4240#64 by bv_omega]
          region))
    have since := Since.release all
    have stillAll : Frozen (user p) mid out := still2.trans same1
    have lent'' := lent'.released since stillAll low some'
    have gap : Apart (r 4 - 4240#64, 4104) (r 4 - 64#64, 72) := by
      have := stack.toShown
      region
    have copy {a : Word} {k : Nat} (own : H.Owned mid a k)
        (one : Apart (readLE heap (e.node + 80#64) 8, n) (a, k))
        (two : Apart (r 4 - 4240#64, 4104) (a, k)) : Copy mid out a a k :=
      keeps_copy since.keeps own (by simpa using ⟨one, two⟩)
    have frame'' : StoreFrame p lib H fs r q m out :=
      frame'.after stillAll (copy (taken_part takenM saved) (blockOff.mono_right saved) gap) df1
        (q4'.trans u4.symm)
    have amount2 : readLE out (e.node + 72#64) 8 = readLE out (r 2) 8 := by
      have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
        simp [CacheShape.renewed]
      have node := copy (lent'.cache.entries _ at_).taken
        (lent'.cache.node_off at_ fun f mem => ((lent'.old _ (.head _)).2 f mem).symm)
        (offS.mono low)
      have first := copy lent'.object.taken (lent'.objectOff _ (by simp))
        ((site.apart _ (List.mem_append_right _ (.head _))).mono (low.trans deep))
      have one : readLE out (e.node + 72#64) 8 = readLE mid (e.node + 72#64) 8 :=
        read_copied (copy_slice node (o := 72) (k := 8) (by omega))
      have two : readLE out (r 2) 8 = readLE mid (r 2) 8 :=
        read_copied (copy_head first (by omega))
      rw [one, two, amount]
    have code3 := frame''.setting.code .addCoin
    x_run code3 661
    refine (storeCopyNew (a := r 2) (x := e.node) frame''.setting (by x_fact) (by x_fact) own
      object offO amount2).bind fun t hold => ?_
    obtain ⟨at_, fsb, stored, q2, same⟩ := hold
    obtain ⟨_, q', g'', fin, seg⟩ := t
    change seg = fs at fsb
    subst at_ fsb
    have back : Keeps [3, 4, 12] q' q := fun i mem => by
      refine (same i (by
        revert mem
        simp only [copyKept, List.mem_cons, List.not_mem_nil, or_false]
        omega)).trans ?_
      obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 12 := by simpa using mem
      all_goals rfl
    have dfq : Forward q' := by
      have kept : q' 48 = q 48 := (same 48 (by decide)).trans rfl
      simpa only [Forward, kept] using df1
    refine reached (StoreEntry.movedCopy entry site lent'' frame'' stored q3 q12 dfq back
      (.inl (q2.trans (ite_eq_left ?_))))
    simp only [q14]
    rfl
  · have short : ¬28 < (RV64.Chain.scriptSize heap e.node).toNat := by
      rw [sext, BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)]
      simpa using small
    rw [(script.resolve_right fun h => short h.1).2] at lent'
    refine (storeCopyOver (a := r 2) (x := e.node) frame'.setting (by x_fact) (by x_fact) own
      object offO amount).bind fun t hold => ?_
    obtain ⟨at_, fsb, stored, q2, same⟩ := hold
    obtain ⟨_, q, g'', out, seg⟩ := t
    change seg = fs at fsb
    subst at_ fsb
    have back : Keeps [3, 4, 12] q u := fun i mem => by
      refine (same i (by
        revert mem
        simp only [copyKept, List.mem_cons, List.not_mem_nil, or_false]
        omega)).trans ?_
      obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 12 := by simpa using mem
      all_goals rfl
    have dfq : Forward q := by
      have kept : q 48 = u 48 := (same 48 (by decide)).trans rfl
      simpa only [Forward, kept] using df
    exact reached (StoreEntry.movedCopy entry site lent' frame' stored u3 u12 dfq back
      (.inl q2))

end BtcLean.Impl.ISA.X86.Chain
