import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Copied
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Filled
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.OldScript
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Ready

/-!
# The move of the coin into the cache

Checked claims:

* `storeNew`: the entry has no coin, because the caller does not allow that a coin is replaced.
* `storeOver`: the entry can have a coin. The function frees the script of this coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w x : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The entry has the coin of the caller. A4 has the new flags. -/
def StoreMoved (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (cell v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (d : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H cell v r u heap ∧ ∃ (z : CacheShape) (xs : List Entry) (e : Entry)
    (ys : List Entry) (d' : Word), z.extra = [] ∧ CoinsBeside (xs ++ ys) coins under o ∧
    e.key = o ∧ (e.fresh = true → under.lookup o = none) ∧ u 8 = e.node ∧
    (u 14 = 1#64 ∨ u 14 = 3#64 ∧ under.lookup o = none) ∧
    StoreFull p H coreRV64CacheSlots B v s w under G c d (r 12) (r 2 - 4480#64, 4480) m
      (z.renewed (xs ++ e.filled c d' :: ys) z.ring) heap

/-- The frame after a step that changes only the entry and the object of the caller. -/
theorem StoreFrame.stored {q : Nat → Word} {out : Memory}
    (frame : StoreFrame p lib H cell v r u heap)
    (object : Owned p.readable p.writable 8 (r 12, 48))
    (own : Owned p.readable p.writable 8 (x, 120))
    (one : Apart (r 2 - 4480#64, 4480) (r 12, 48)) (two : Apart (r 2 - 4480#64, 4480) (x, 120))
    (changes : Changes [(r 12, 48), (x, 120)] heap out) (kept : Keeps storeKept q u) :
    StoreFrame p lib H cell v r q out := by
  obtain ⟨held, u9, u18, u20, u22, u23⟩ := frame
  have still : Frozen p heap out := changes_frozen changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩)
  refine ⟨held.after still (changes_copy changes ?_) (kept 2 (by decide)) fun i mem =>
    kept i (by revert i; decide), (kept 9 (by decide)).trans u9, (kept 18 (by decide)).trans u18,
    (kept 20 (by decide)).trans u20, (kept 22 (by decide)).trans u22,
    (kept 23 (by decide)).trans u23⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨by region, by region⟩

/-- The facts about the entry and about the caller's coin that both cases need. -/
theorem StoreSite.lend {z : CacheShape} {xs ys : List Entry} {e : Entry}
    (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (entry : StoreEntry p H coreRV64CacheSlots B v coins s w under G o
      (r 2 - 4480#64, 4480) m z xs e ys heap) :
    StoreLent p H coreRV64CacheSlots B v s w under G c d (r 12) (r 2 - 4480#64, 4480) m
        (z.renewed (xs ++ e.lend :: ys) z.ring) e.blocks heap ∧
      Owned p.readable p.writable 8 (e.node, 120) ∧
      Apart (r 2 - 4480#64, 4480) (e.node, 120) ∧ Apart (r 12, 48) (e.node, 120) := by
  have lent := entry.lend site.object site.stackTaken (fun f mem => (site.off f mem).symm)
    site.apart site.block
  have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
    simp [CacheShape.renewed]
  exact ⟨lent, (lent.cache.entries _ at_).own,
    lent.cache.node_off (e := e.lend) at_ fun f mem => (lent.stack.2 f (by simp [mem])).symm,
    lent.cache.node_off (e := e.lend) at_ fun f mem => (lent.objectOff f (by simp [mem])).symm⟩

/-- The copy completes the move. -/
theorem StoreEntry.moved {z : CacheShape} {xs ys : List Entry} {e : Entry} {q : Nat → Word}
    {mid out : Memory}
    (entry : StoreEntry p H coreRV64CacheSlots B v coins s w under G o
      (r 2 - 4480#64, 4480) m z xs e ys heap)
    (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (lent : StoreLent p H coreRV64CacheSlots B v s w under G c d (r 12) (r 2 - 4480#64, 4480) m
      (z.renewed (xs ++ e.lend :: ys) z.ring) [] mid)
    (frame : StoreFrame p lib H cell v r u mid) (stored : CoinStored (r 12) e.node mid out)
    (u8 : u 8 = e.node) (q14 : q 14 = 1#64 ∨ q 14 = 3#64 ∧ under.lookup o = none)
    (kept : Keeps storeKept q u) :
    StoreMoved p lib H B cell v coins s w under G o c d r m q out := by
  obtain ⟨-, own, offS, -⟩ := site.lend entry
  obtain ⟨d', -, full⟩ := lent.filled stored.changes stored.copy stored.origin stored.size
  have changes : Changes [(r 12, 48), (e.node, 120)] mid out := stored.changes.parts (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨_, .head _, part_slice (o := 36) (by omega)⟩,
      ⟨_, .tail _ (.head _), part_slice (o := 72) (by omega)⟩⟩)
  exact ⟨frame.stored site.object.object own (site.apart _ (by simp)) offS changes kept, z, xs, e,
    ys, d', entry.whole, entry.beside, entry.key, entry.fresh,
    (kept 8 (by decide)).trans u8, q14, full⟩

/-- The step that writes the amount. -/
private theorem amountChanges {a : Word} {mid : Memory}
    (changes : Changes [(x + 72#64, 8)] heap mid) :
    Changes [(x + 72#64, 48)] heap mid ∧ Changes [(a, 48), (x, 120)] heap mid :=
  ⟨changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩),
    changes.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), part_slice (by omega)⟩)⟩

set_option maxRecDepth 65536 in
/-- The machine code for an entry without a coin. -/
private theorem newCode {f : Word} (setting : CoinSetting p lib H cell heap) (u8 : u 8 = x)
    (u9 : u 9 = r 12) (own : Owned p.readable p.writable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (r 12, 48)) (gap : Apart (r 12, 48) (x, 120))
    (value : readLE heap (x + 72#64) 8 = spentValue) (size : readLE heap (x + 108#64) 4 = 0#64)
    (flags : readLE heap (x + 64#64) 1 = f) :
    Leads p lib ⟨coreRV64AddCoinBase + 224#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 310#64)
      fun q out => ∃ mid, Changes [(x + 72#64, 8)] heap mid ∧ CoinStored (r 12) x mid out ∧
        q 14 = (if (f &&& 1#64) ^^^ 1#64 = 0#64 then 1#64 else 3#64) ∧ Keeps storeKept q u) := by
  have start := fun (out : Memory) (still : Frozen p heap out) => setting.frozen still
  have code' := setting.code .addCoin
  clear setting
  rv_run code' 256
  rv_run code' 256
  refine leads_known (known := fun q => q 19 = (f &&& 1#64) ^^^ 1#64 ∧ Keeps storeKept q u)
    ⟨by rv_fact, by rv_keeps⟩ ?_
  rintro q ⟨q19, kept⟩
  refine leads_pause (known := fun out => Changes [(x + 72#64, 8)] heap out ∧
    readLE out (x + 72#64) 8 = readLE out (r 12) 8) ⟨by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨changes, amount⟩
  have still : Frozen p heap mid := changes_frozen (amountChanges (a := r 12) changes).2 (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩)
  refine (storeCopyNew (start mid still) ((kept 8 (by decide)).trans u8)
    ((kept 9 (by decide)).trans u9) own object gap amount).bind fun t hold => ?_
  obtain ⟨at_, stored, last, same⟩ := hold
  obtain ⟨_, w, out⟩ := t
  dsimp only at at_ stored last same
  subst at_
  rw [q19] at last
  exact reached ⟨mid, changes, stored, last, fun i mem => (same i mem).trans (kept i mem)⟩

/-- The entry has no coin. -/
theorem storeNew (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreReady p lib H B cell v coins s w under G o r m u heap)
    (none : coins.lookup o = none) :
    Leads p lib ⟨coreRV64AddCoinBase + 224#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 310#64)
      (StoreMoved p lib H B cell v coins s w under G o c d r m)) := by
  obtain ⟨frame, z, xs, e, ys, u8, entry⟩ := now
  obtain ⟨lent, own, offS, offO⟩ := site.lend entry
  obtain ⟨gone, clean⟩ := entry.spent none
  have object := site.object.object
  have slot := entry.cache.entries e (entry.order ▸ by simp)
  have spent := slot.coin
  unfold EntryCoin at spent
  rw [gone] at spent
  obtain ⟨value, size⟩ := spent.resolve_left (by simp [entry.settled])
  rw [BitVec.add_assoc] at size
  rw [show e.blocks = [] by rw [Entry.blocks, gone]] at lent
  refine (newCode frame.held.setting u8 frame.u9 own object offO value size slot.flags).bind
    fun t hold => ?_
  obtain ⟨at_, mid, changes, stored, last, same⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ stored last same
  subst at_
  have parts := amountChanges (a := r 12) changes
  refine reached (entry.moved site (lent.touched parts.1)
    (frame.stored object own (site.apart _ (by simp)) offS parts.2 fun i _ => rfl) stored u8 ?_
    same)
  cases dirty : e.dirty with
  | true =>
    refine .inl (last.trans (ite_eq_left ?_))
    unfold Entry.flags
    rw [dirty]
    cases e.fresh <;> decide
  | false =>
    refine .inr ⟨last.trans (ite_eq_right ?_), clean dirty⟩
    unfold Entry.flags
    rw [dirty]
    cases e.fresh <;> decide

set_option maxRecDepth 65536 in
/-- The machine code that writes the amount and tests the old size. -/
private theorem overCode (setting : CoinSetting p lib H cell heap) (u8 : u 8 = x)
    (u9 : u 9 = r 12) (own : Owned p.readable p.writable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (r 12, 48)) (gap : Apart (r 12, 48) (x, 120)) :
    Leads p lib ⟨coreRV64AddCoinBase + 548#64, u, heap⟩ fun t =>
      Changes [(x + 72#64, 8)] heap t.mem ∧ readLE t.mem (x + 72#64) 8 = readLE t.mem (r 12) 8 ∧
        Keeps storeKept t.regs u ∧ (t.pc = coreRV64AddCoinBase + 560#64 ∧
            ¬28 < (scriptSize heap x).toNat ∨
          t.pc = coreRV64AddCoinBase + 646#64 ∧ 28 < (scriptSize heap x).toNat) := by
  have code' := setting.code .addCoin
  clear setting
  rv_run code' 560 646
  refine leads_known (known := fun q => Keeps storeKept q u) (by rv_keeps) fun q kept => ?_
  refine leads_pause (known := fun out => Changes [(x + 72#64, 8)] heap out ∧
    readLE out (x + 72#64) 8 = readLE out (r 12) 8) ⟨by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨changes, amount⟩
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact .done ⟨changes, amount, kept, .inr ⟨rfl, yes⟩⟩
  · exact .done ⟨changes, amount, kept, .inl ⟨rfl, no⟩⟩

/-- The entry can have a coin. -/
theorem storeOver (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreReady p lib H B cell v coins s w under G o r m u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 548#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 310#64)
      (StoreMoved p lib H B cell v coins s w under G o c d r m)) := by
  obtain ⟨frame, z, xs, e, ys, u8, entry⟩ := now
  obtain ⟨lent, own, offS, offO⟩ := site.lend entry
  have object := site.object.object
  have slot := entry.cache.entries e (entry.order ▸ by simp)
  have script := slot.script entry.settled site.stack.write.1 fun b mem =>
    ((lent.stack).2 b (by simp [mem])).symm
  refine (overCode frame.held.setting u8 frame.u9 own object offO).bind fun t hold => ?_
  obtain ⟨changes, amount, kept, way⟩ := hold
  obtain ⟨pc, q, mid⟩ := t
  dsimp only at changes amount kept way
  have parts := amountChanges (a := r 12) changes
  have next := lent.touched parts.1
  have frame := frame.stored object own (site.apart _ (by simp)) offS parts.2 kept
  have q8 := (kept 8 (by decide)).trans u8
  rcases way with ⟨rfl, short⟩ | ⟨rfl, long⟩
  · rw [(script.resolve_right fun h => short h.1).2] at next
    refine (storeCopyOver frame.held.setting q8 frame.u9 own object offO amount).bind
      fun t hold => ?_
    obtain ⟨at_, stored, last, same⟩ := hold
    obtain ⟨_, w, out⟩ := t
    dsimp only at at_ stored last same
    subst at_
    exact reached (entry.moved site next frame stored q8 (.inl last) same)
  · obtain ⟨-, n, some, blocks, -⟩ := script.resolve_left fun h => h.1 long
    rw [blocks] at next
    have ptr : readLE mid (e.node + 80#64) 8 = readLE heap (e.node + 80#64) 8 := by
      rv_fact
    refine (storeFree frame.held.setting frame.held.top site.stack (q8 ▸ own.toShown)
      (by rw [q8]; exact ptr) (next.old _ (.head _)).1).bind fun t hold => ?_
    obtain ⟨at_, zero, keep, still, release⟩ := hold
    obtain ⟨_, w, out⟩ := t
    dsimp only at at_ zero keep still release
    subst at_
    have low : Part (r 2 - 4224#64, 4096) (r 2 - 4480#64, 4480) := by have := site.stack; region
    have since := Since.release release
    have clean := next.released since still low some
    have oldOff := next.stack.2 _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))
    have copy {a : Word} {k : Nat} (own : H.Owned mid a k)
        (one : Apart (readLE heap (e.node + 80#64) 8, n) (a, k))
        (two : Apart (r 2 - 4224#64, 4096) (a, k)) : Copy mid out a a k :=
      keeps_copy since.keeps own (by simpa using ⟨one, two⟩)
    have head : Part (r 2 - 128#64, 128) (r 2 - 4480#64, 4480) := by
      have := site.stack
      region
    have frame₂ : StoreFrame p lib H cell v r w out := by
      refine ⟨frame.held.after still (copy (taken_part next.stack.1 head) (oldOff.mono_right head)
        (by have := site.stack; region)) (keep 2 (by decide)) fun i mem =>
          keep i (by revert i; decide), (keep 9 (by decide)).trans frame.u9,
        (keep 18 (by decide)).trans frame.u18, (keep 20 (by decide)).trans frame.u20,
        (keep 22 (by decide)).trans frame.u22, (keep 23 (by decide)).trans frame.u23⟩
    have amount₂ : readLE out (e.node + 72#64) 8 = readLE out (r 12) 8 := by
      have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
        simp [CacheShape.renewed]
      have node := copy (next.cache.entries _ at_).taken
        (next.cache.node_off at_ fun f mem => ((next.old _ (.head _)).2 f mem).symm)
        (offS.mono low)
      have first := copy next.object.taken (next.objectOff _ (by simp))
        ((site.apart (r 2 - 4480#64, 4480) (by simp)).mono low)
      have one : readLE out (e.node + 72#64) 8 = readLE mid (e.node + 72#64) 8 :=
        read_copied (copy_slice node (o := 72) (k := 8) (by omega))
      have two : readLE out (r 12) 8 = readLE mid (r 12) 8 :=
        read_copied (copy_head first (by omega))
      rw [one, two, amount]
    refine (storeCopyNew frame₂.held.setting ((keep 8 (by decide)).trans q8) frame₂.u9 own object
      offO amount₂).bind fun t hold => ?_
    obtain ⟨at_, stored, last, same⟩ := hold
    obtain ⟨_, w₂, out₂⟩ := t
    dsimp only at at_ stored last same
    subst at_
    exact reached (entry.moved site clean frame₂ stored ((keep 8 (by decide)).trans q8)
      (.inl (last.trans (ite_eq_left zero))) same)

end BtcLean.Impl.ISA.RV64.Chain
