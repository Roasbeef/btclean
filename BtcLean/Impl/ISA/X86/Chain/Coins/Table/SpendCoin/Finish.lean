import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCut
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheFlag
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSet
import BtcLean.Impl.ISA.StoreSwap
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.EraseNode
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.SpendCoin.Move

/-!
# The end of `SpendCoin` on x86-64

The function removes a fresh entry, because the view below has no coin for it. Another entry stays
as a dirty entry without a coin.

Checked claims:

* `spendReturn`: the last part of the function restores the registers.
* `spendErase`: the removal of a fresh entry.
* `spendSettle`: the write of a spent coin to another entry.
* `spendKeep`: the flags of that entry, and its place in the ring.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheBelow CacheCoins CacheHolds CacheShape CoinBase
  Entry Since TempCoin TouchRange ViewStep below_apart below_head below_owned below_part cacheRoom
  changes_copy
  changes_frozen coinBlock copy_slice fixed_copy part_slice spentValue stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {c : Coin} {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- What the caller has after a last step that leaves the coin and the stack of the caller
alone. -/
theorem TakeSite.done {z : CacheShape} {F G' S : List (Word × Nat)} {d : Word} {out : Memory}
    (site : TakeSite p lib H B v coins s w under G o c k fs r m)
    (first : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 176), (r 2, 48)] (B.cost + 7) m (F ++ G' ++ coinBlock d c) heap)
    (moved : TempCoin (user p) H (r 2) c d heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ F ++ G', Apart f b)
    (last : ViewStep (user p) H (cacheRoom B v) (F ++ G') S 0 heap (z.ranges v ++ G') out)
    (part : ∀ q ∈ S, Part q (stackBelow (r 4) (k + 176)))
    (holds : CacheHolds (user p) H coreAMD64CacheSlots B v (coins.erase o) z w under G' out) :
    RV64.Chain.Taken (user p) H coreAMD64CacheSlots B v (coins.erase o) s w under G c (r 2)
      [stackBelow (r 4) (k + 176), (r 2, 48)] m out := by
  have inside : Part (stackBelow (r 4) (k + 176))
      (r 4 - BitVec.ofNat 64 (k + 176), k + 184) := .head (by omega)
  obtain ⟨-, offStack⟩ := first.stays site.stackTaken site.off
  obtain ⟨-, offObject⟩ := first.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  refine ⟨z, G', d, holds, ?_, moved.through last.through (List.forall_mem_append.mpr
    ⟨fun f mem => offObject f (List.mem_append_left _ mem), fun q mem => ?_⟩)
      fun b mem => List.forall_mem_append.mpr ⟨gap b mem, fun q sub => ?_⟩,
    fun b mem => last.spread.apart (moved.block_taken b mem) (gap b mem)⟩
  · exact first.trans last.wider fun q mem =>
      .inl ⟨_, List.mem_append_right _ (.head _), part q mem⟩
  · exact (site.apart _ (List.mem_append_right _ (.head _))).mono ((part q mem).trans inside)
  · exact (offStack b (List.mem_append_right _ mem)).symm.mono ((part q sub).trans inside)

set_option maxRecDepth 65536 in
/-- The last part of the function. -/
theorem spendReturn (site : TakeSite p lib H B v coins s w under G o c k fs r m)
    (frame : SpendFrame p lib H v fs r u m heap)
    (done : RV64.Chain.Taken (user p) H coreAMD64CacheSlots B v (coins.erase o) s w under G c (r 2)
      [stackBelow (r 4) (k + 176), (r 2, 48)] m heap) :
    Leads p lib ⟨coreAMD64SpendCoinBase + 203#64, u, g, heap, fs⟩
      (TakeDone p H B v coins s w under G o c k fs r f m) := by
  obtain ⟨stack, -, -⟩ := site.low
  have link := site.link
  obtain ⟨setting, df, u4, u5, u12, u14, u15, back, s13, s12, s5, s3, sg⟩ := frame
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  have top := site.top
  have keeps : H.Keeps (s.ranges v ++ G ++ [stackBelow (r 4) (k + 176), (r 2, 48)]) m heap := by
    obtain ⟨z, G', d, -, step, -⟩ := done
    exact step.through.keeps
  have code' := setting.code .spendCoin
  x_run code'
  x_run code'
  refine handed_back rfl (by x_fact) ?_ (by
    simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
      ite_eq_right (by decide : ¬(48 : Nat) = 2), ite_eq_right (by decide : ¬(48 : Nat) = 3),
      ite_eq_right (by decide : ¬(48 : Nat) = 4), ite_eq_right (by decide : ¬(48 : Nat) = 5),
      ite_eq_right (by decide : ¬(48 : Nat) = 12),
      ite_eq_right (by decide : ¬(48 : Nat) = 13)] using df) keeps ⟨by x_fact, done⟩
  intro i mem
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The entry is fresh, so the function removes it. -/
theorem spendErase (site : TakeSite p lib H B v coins s w under G o c k fs r m)
    (frame : SpendFrame p lib H v fs r u m heap) {z : CacheShape} {G' : List (Word × Nat)}
    {xs ys : List Entry} {e : Entry} {d : Word} (order : z.entries = xs ++ e :: ys)
    (once : (z.entries.map Entry.key).Nodup) (key : e.key = o) (u3 : u 3 = e.node)
    (means : CacheCoins z coins under) (size : readLE heap (e.node + 108#64) 4 = 0#64)
    (moved : TempCoin (user p) H (r 2) c d heap)
    (cache : CacheAt (user p) H v (z.renewed (xs ++ e.lend :: ys) z.ring) heap)
    (below : CacheBelow (user p) H coreAMD64CacheSlots B v w under ((z.renewed
      (xs ++ e.lend :: ys) z.ring).ranges v) G' heap)
    (step : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 176), (r 2, 48)] (B.cost + 7) m
        ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G' ++ coinBlock d c) heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G',
      Apart f b) (fresh : e.fresh = true) :
    Leads p lib ⟨coreAMD64SpendCoinBase + 179#64, u, g, heap, fs⟩
      (TakeDone p H B v coins s w under G o c k fs r f m) := by
  obtain ⟨setting, df, u4, u5, u12, u14, u15, back, s13, s12, s5, s3, sg⟩ := id frame
  have host := setting.host
  have guardFixed := host.guardFixed
  have entry := cache.entries e.lend (by simp [CacheShape.renewed])
  have own : Owned (reads p) (writes p) 8 (e.node, 120) := entry.own
  have flags : readLE heap (e.node + 64#64) 1 = e.flags := entry.flags
  have word : e.flags = (if e.dirty then 1#64 else 0#64) + if e.fresh then 2#64 else 0#64 := rfl
  have bit : (e.flags.setWidth 8 &&& 2#8) ≠ 0#8 := by
    rw [word, fresh]
    cases e.dirty <;> decide
  have deep := site.deep
  have round := site.round
  have call : Owned (reads p) (writes p) 16 (r 4 - 184#64, 128) := by
    have own := below_owned (p := user p) site.stack (i := 56) (j := 128) (n := k + 176)
      (by omega) (by omega)
    change Owned (reads p) (writes p) 16 (r 4 - 56#64 - 128#64, 128) at own
    rwa [show r 4 - 56#64 - 128#64 = r 4 - 184#64 by bv_omega] at own
  have code' := setting.code .spendCoin
  x_run code'
  rw [ite_eq_right bit]
  x_run code'
  have push : Changes [(r 4 - 64#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551552#64) 6952283#64) := by region
  have ret : readLE (storeLE 8 heap (r 4 + 18446744073709551552#64) 6952283#64)
      (r 4 - 64#64) 8 = 6952283#64 := by x_fact
  generalize storeLE 8 heap (r 4 + 18446744073709551552#64) 6952283#64 = mid at push ret ⊢
  rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega]
  obtain ⟨takenS, offS⟩ := step.stays site.stackTaken site.off
  have small : Part (r 4 - 184#64, 128) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) := by
    have part := below_part (a := r 4) (i := 56) (j := 128) (n := k + 176) (by omega)
    change Part (r 4 - 56#64 - 128#64, 128) (stackBelow (r 4) (k + 176)) at part
    rw [show r 4 - 56#64 - 128#64 = r 4 - 184#64 by bv_omega] at part
    exact part.trans (.head (by omega))
  have callIn : Part (r 4 - 64#64, 8) (r 4 - 184#64, 128) := by region
  have gapS := fun f mem => ((offS f (List.mem_append_left _ mem)).mono_right small).symm
  have pushed := (Since.changes (H := H) push (List.forall_mem_singleton.mpr
    (taken_part takenS (callIn.trans small)))).plain (F := [])
  have write : RV64.Span (writes p) (r 4 - 64#64) 8 := by
    have := call.write.field 120 8 (by omega)
    rwa [show r 4 - 184#64 + BitVec.ofNat 64 120 = r 4 - 64#64 by
      rw [show BitVec.ofNat 64 120 = 120#64 from rfl]
      bv_omega] at this
  obtain ⟨cacheMid, belowMid, first⟩ := below.beside cache push
    (taken_part takenS (callIn.trans small)) write fun f mem => (gapS f mem).mono callIn
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (List.forall_mem_singleton.mpr write)
  have sizeMid : readLE mid (e.node + 108#64) 4 = 0#64 := by
    have part : Part (e.node + 108#64, 4) (e.node, 120) := by region
    have inside : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
      simp [CacheShape.renewed]
    obtain ⟨g', gIn, gPart⟩ := cache.cell_inside (CacheShape.range_mem inside)
    exact (read_copied (changes_copy push (List.forall_mem_singleton.mpr
      (((gapS g' (List.mem_append_left _ gIn)).mono callIn).mono_right
        (part.trans gPart))))).trans size
  have inner : EraseNodeSite p lib H v (z.renewed (xs ++ e.lend :: ys) z.ring) xs e.lend ys fs
      (put (put (put (put u 7 (v + 368#64)) 6 e.node) 4 (r 4 - 64#64)) 0
        (BitVec.setWidth 64 (BitVec.setWidth 8 e.flags))) mid := by
    have down : r 4 - 64#64 - 120#64 = r 4 - 184#64 := by bv_omega
    refine ⟨frame.setting.frozen still, ?link, ?df, ?stack, ?top, ?stackTaken, cacheMid, ?off, rfl,
      rfl,
      ?short, ?table, ?node⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack =>
      rw [down]
      region
    case top =>
      have := call.toShown
      region
    case stackTaken =>
      rw [down]
      exact pushed.owned (F := []) (taken_part takenS small) (by simp)
    case off =>
      rw [down]
      exact fun f mem => (gapS f (List.mem_append_left _ mem))
    case short =>
      rw [sizeMid]
      decide
  refine leads_handed (leads_eraseNode inner) host.keep ?_
  intro q g1 out top' kept' df' _ done frozen
  obtain ⟨-, cache', since⟩ := done
  simp only [↓readPut] at top' since ⊢
  rw [ret]
  have down : r 4 - 64#64 - 120#64 = r 4 - 184#64 := by bv_omega
  rw [down] at since
  obtain ⟨takenM, -⟩ := (first.stays takenS fun f mem => (offS f (List.mem_append_left _ mem)))
  have gapT : ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G',
      Apart (r 4 - 184#64, 120) f := fun f mem =>
    (gapS f mem).mono (.head (by omega))
  obtain ⟨below', next⟩ := belowMid.erased cacheMid rfl rfl cache' since frozen gapT
  have copy : Copy mid out (r 4 - 48#64) (r 4 - 48#64) 56 := by
    have part : Part (r 4 - 48#64, 56) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) :=
      (show Part (r 4 - 48#64, 56) (r 4 - 56#64, 64) by region).trans site.low.2.2
    refine next.copy (taken_part takenM part) (List.forall_mem_append.mpr
      ⟨fun f mem => (offS f (List.mem_append_left _ mem)).mono_right part,
        List.forall_mem_singleton.mpr ?_⟩)
    region
  have frameMid : SpendFrame p lib H v fs r u m mid := frame.after still
    (changes_copy push (List.forall_mem_singleton.mpr (by region))) df rfl rfl rfl rfl rfl
  have keep (i : Nat) (mem : i ∈ saved) := kept' i mem
  have q4 : q 4 = u 4 := by rw [top', u4]; bv_omega
  have frame' : SpendFrame p lib H v fs r q m out := frameMid.after frozen copy df' q4
    ((keep 5 (by decide)).trans (by simp only [↓readPut]; try exact u5.symm))
    ((keep 12 (by decide)).trans (by simp only [↓readPut]; try exact u12.symm))
    ((keep 14 (by decide)).trans (by simp only [↓readPut]; try exact u14.symm))
    ((keep 15 (by decide)).trans (by simp only [↓readPut]; try exact u15.symm))
  refine spendReturn site frame'
    (site.done (z := (z.renewed (xs ++ e.lend :: ys) z.ring).erased e.lend (xs ++ ys)) step moved
      gap ((first.parts (T := [(r 4 - 184#64, 128)])
        (List.forall_mem_singleton.mpr ⟨_, .head _, callIn⟩)).trans next
        (List.forall_mem_singleton.mpr (.inl ⟨_, List.mem_append_right _ (.head _),
          .head (by omega)⟩))) (List.forall_mem_singleton.mpr ?_) ⟨below', cache',
        means.dropped once order rfl means.whole (means.fresh e (order ▸ by simp) fresh) ?_
          fun x differ => ?_⟩)
  · have part := below_part (a := r 4) (i := 56) (j := 128) (n := k + 176) (by omega)
    change Part (r 4 - 56#64 - 128#64, 128) (stackBelow (r 4) (k + 176)) at part
    rwa [show r 4 - 56#64 - 128#64 = r 4 - 184#64 by bv_omega] at part
  · rw [key]
    exact Finmap.lookup_erase _ _
  · exact Finmap.lookup_erase_ne (key ▸ differ)

set_option maxRecDepth 65536 in
/-- The entry has its flags, and the function writes a spent coin to it. The byte of the flags is
written after the value of the coin, so the facts about the cache are those of the memory with
this byte. -/
theorem spendSettle (site : TakeSite p lib H B v coins s w under G o c k fs r m)
    {z : CacheShape} {F G' : List (Word × Nat)} {xs ys : List Entry} {e : Entry} {d : Word}
    {ring : List Word} {mid : Memory} (setting : CoinSetting p lib H fs mid)
    (frame : SpendFrame p lib H v fs r u m (storeLE 1 mid (e.node + 64#64) 1#64))
    (order : z.entries = xs ++ e :: ys) (once : (z.entries.map Entry.key).Nodup) (key : e.key = o)
    (u3 : u 3 = e.node) (u0 : u 0 = 0#64 ∨ u 0 = 1#64) (means : CacheCoins z coins under)
    (size : readLE mid (e.node + 108#64) 4 = 0#64) (moved : TempCoin (user p) H (r 2) c d heap)
    (first : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 176), (r 2, 48)] (B.cost + 7) m (F ++ G' ++ coinBlock d c) heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ F ++ G', Apart f b)
    (cache : CacheAt (user p) H v (z.renewed (xs ++ e.lend.flagged true false :: ys) ring)
      (storeLE 1 mid (e.node + 64#64) 1#64))
    (below : CacheBelow (user p) H coreAMD64CacheSlots B v w under
      ((z.renewed (xs ++ e.lend.flagged true false :: ys) ring).ranges v) G'
      (storeLE 1 mid (e.node + 64#64) 1#64))
    (step : ViewStep (user p) H (cacheRoom B v) (F ++ G') [] 0 heap
      ((z.renewed (xs ++ e.lend.flagged true false :: ys) ring).ranges v ++ G')
      (storeLE 1 mid (e.node + 64#64) 1#64)) :
    Leads p lib ⟨coreAMD64SpendCoinBase + 331#64, u, g, mid, fs⟩
      (TakeDone p H B v coins s w under G o c k fs r f m) := by
  have own : Owned (reads p) (writes p) 8 (e.node, 120) :=
    (cache.entries (e.lend.flagged true false) (by simp [CacheShape.renewed])).own
  have code' := setting.code .spendCoin
  x_run code' 203
  x_run code' 203
  x_run code' 203
  have byte : BitVec.setWidth 64 (BitVec.setWidth 8
      (BitVec.setWidth 64 (BitVec.setWidth 32 (u 0) ||| 1#32))) = 1#64 := by
    rcases u0 with zero | one
    · rw [zero]
      decide
    · rw [one]
      decide
  have gapF : Apart (e.node + 64#64, 1) (e.node + 72#64, 8) := by region
  rw [byte, store_swap gapF]
  have sizeMid : readLE (storeLE 1 mid (e.node + 64#64) 1#64) (e.node + 108#64) 4 = 0#64 :=
    (read_copied (changes_copy (show Changes [(e.node + 64#64, 1)] mid
      (storeLE 1 mid (e.node + 64#64) 1#64) by region)
      (List.forall_mem_singleton.mpr (by region)))).trans size
  generalize storeLE 1 mid (e.node + 64#64) 1#64 = now at frame cache below step sizeMid ⊢
  have changes : Changes [(e.node + 72#64, 8), (e.node + 112#64, 4)] now
      (storeLE 4 (storeLE 8 now (e.node + 72#64) 18446744073709551615#64) (e.node + 112#64)
        0#64) := by region
  have value : readLE (storeLE 4 (storeLE 8 now (e.node + 72#64) 18446744073709551615#64)
      (e.node + 112#64) 0#64) (e.node + 72#64) 8 = spentValue := by x_fact
  have none : readLE (storeLE 4 (storeLE 8 now (e.node + 72#64) 18446744073709551615#64)
      (e.node + 112#64) 0#64) (e.node + 108#64) 4 = 0#64 :=
    (read_copied (changes_copy changes (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region⟩))).trans sizeMid
  generalize storeLE 4 (storeLE 8 now (e.node + 72#64) 18446744073709551615#64)
    (e.node + 112#64) 0#64 = out at changes value none ⊢
  have cache' := cache.settled rfl rfl changes value none
  obtain ⟨below', next⟩ := below.touched cache rfl cache' rfl changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨.inl (part_slice (o := 72) (by omega)), .inl (part_slice (o := 112) (by omega))⟩)
  obtain ⟨takenS, offS⟩ := first.stays site.stackTaken site.off
  obtain ⟨takenM, offM⟩ := step.stays takenS fun f mem => offS f (List.mem_append_left _ mem)
  have copy : Copy now out (r 4 - 48#64) (r 4 - 48#64) 56 := by
    have part : Part (r 4 - 48#64, 56) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) :=
      (show Part (r 4 - 48#64, 56) (r 4 - 56#64, 64) by region).trans site.low.2.2
    exact next.copy (taken_part takenM part) fun f mem => (offM f (by simpa using mem)).mono_right
      part
  have df := frame.df
  refine spendReturn site (frame.after next.still copy
    (by simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
      ite_eq_right (by decide : ¬(48 : Nat) = 1), ite_eq_right (by decide : ¬(48 : Nat) = 2),
      ite_eq_right (by decide : ¬(48 : Nat) = 7)] using df) (by simp only [↓readPut])
    (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
    (by simp only [↓readPut]))
    (site.done (z := (z.renewed (xs ++ e.lend.flagged true false :: ys) ring).renewed
      (xs ++ { e.lend.flagged true false with lent := false } :: ys) ring) first moved gap
      (step.trans next (by simp)) (by simp) ⟨below', cache',
        means.renewed once order rfl means.whole rfl rfl rfl (by simp) ?_ fun x differ => ?_⟩)
  · rw [key]
    exact Finmap.lookup_erase _ _
  · exact Finmap.lookup_erase_ne (key ▸ differ)

set_option maxRecDepth 65536 in
/-- The entry is not fresh, so it stays in the cache as a dirty entry. -/
theorem spendKeep (site : TakeSite p lib H B v coins s w under G o c k fs r m)
    (frame : SpendFrame p lib H v fs r u m heap) {z : CacheShape} {G' : List (Word × Nat)}
    {xs ys : List Entry} {e : Entry} {d : Word} (order : z.entries = xs ++ e :: ys)
    (once : (z.entries.map Entry.key).Nodup) (key : e.key = o) (u3 : u 3 = e.node)
    (means : CacheCoins z coins under) (size : readLE heap (e.node + 108#64) 4 = 0#64)
    (moved : TempCoin (user p) H (r 2) c d heap)
    (cache : CacheAt (user p) H v (z.renewed (xs ++ e.lend :: ys) z.ring) heap)
    (below : CacheBelow (user p) H coreAMD64CacheSlots B v w under ((z.renewed
      (xs ++ e.lend :: ys) z.ring).ranges v) G' heap)
    (step : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 176), (r 2, 48)] (B.cost + 7) m
        ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G' ++ coinBlock d c) heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G',
      Apart f b) (fresh : e.fresh = false) :
    Leads p lib ⟨coreAMD64SpendCoinBase + 179#64, u, g, heap, fs⟩
      (TakeDone p H B v coins s w under G o c k fs r f m) := by
  obtain ⟨takenS, offS⟩ := step.stays site.stackTaken site.off
  have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
    simp [CacheShape.renewed]
  have go (T : List (Word × Nat)) (ring : List Word) (q : Nat → Word) (g' : Flags) (mid : Memory)
      (changes : Changes T heap (storeLE 1 mid (e.node + 64#64) 1#64))
      (touch : ∀ q ∈ T, TouchRange v (z.renewed (xs ++ e.lend :: ys) z.ring) e.lend q)
      (cache' : CacheAt (user p) H v (z.renewed (xs ++ e.lend.flagged true false :: ys) ring)
        (storeLE 1 mid (e.node + 64#64) 1#64))
      (setting : CoinSetting p lib H fs mid)
      (size' : readLE mid (e.node + 108#64) 4 = 0#64) (q3 : q 3 = e.node)
      (q0 : q 0 = 0#64 ∨ q 0 = 1#64) (dfq : Forward q)
      (same : Keeps [4, 5, 12, 14, 15] q u) :
      Leads p lib ⟨coreAMD64SpendCoinBase + 331#64, q, g', mid, fs⟩
        (TakeDone p H B v coins s w under G o c k fs r f m) := by
    obtain ⟨below', next⟩ := below.touched cache rfl cache' rfl changes touch
    have copy : Copy heap (storeLE 1 mid (e.node + 64#64) 1#64) (r 4 - 48#64) (r 4 - 48#64)
        56 := by
      have part : Part (r 4 - 48#64, 56) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) :=
        (show Part (r 4 - 48#64, 56) (r 4 - 56#64, 64) by region).trans site.low.2.2
      exact next.copy (taken_part takenS part) fun f mem =>
        (offS f (List.mem_append_left _ (by simpa using mem))).mono_right part
    exact spendSettle site setting (frame.after next.still copy dfq (same 4 (by decide))
      (same 5 (by decide)) (same 12 (by decide)) (same 14 (by decide)) (same 15 (by decide)))
      order once key q3 q0 means size' moved step gap cache' below' next
  have entry := cache.entries e.lend at_
  have own : Owned (reads p) (writes p) 8 (e.node, 120) := entry.own
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have flags : readLE heap (e.node + 64#64) 1 = e.flags := entry.flags
  have u12 := frame.u12
  have df := frame.df
  have code' := frame.setting.code .spendCoin
  have fits : e.flags = if e.dirty then 1#64 else 0#64 := by simp [Entry.flags, fresh]
  have away := cache.node_object at_
  change Apart (v, 456) (e.node, 120) at away
  cases dirty : e.dirty with
  | true =>
    rw [fits, dirty] at flags
    change _ = 1#64 at flags
    have set (out : Memory) := cache.reflagged (dirty := true) (fresh := false) (heap := out) rfl
      (.inl dirty) (.inl rfl)
    clear cache below step entry means moved
    x_run code' 331
    x_run code' 331
    have now : Changes [(e.node + 64#64, 1)] heap (storeLE 1 heap (e.node + 64#64) 1#64) := by
      region
    refine go [(e.node + 64#64, 1)] z.ring _ _ heap now
      (List.forall_mem_singleton.mpr (.inl (part_slice (o := 64) (by omega))))
      (set _ now (by change _ = 1#64; x_fact; decide)) frame.setting size (by x_fact)
      (.inr (by x_fact))
      (by simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0)] using df)
      (by x_keeps)
  | false =>
    rw [fits, dirty] at flags
    change _ = 0#64 at flags
    have set (out : Memory) := cache.flagged (dirty := true) (fresh := false) (heap := out) rfl
      ⟨dirty, fresh⟩ (.inl rfl)
    have facts := cache.tail rfl ⟨dirty, fresh⟩
    have touch : TouchRange v (z.renewed (xs ++ e.lend :: ys) z.ring) e.lend
        (z.ring.getLastD (v + 256#64) + 48#64, 8) :=
      .inr ⟨_, CacheShape.tail_mem z v, by region⟩
    dsimp only [CacheShape.renewed] at set facts
    revert set facts touch
    generalize z.ring.getLastD (v + 256#64) = tail
    rintro set ⟨low, ownT, gapT, gapV⟩ touch
    clear cache below step entry means moved
    x_run code' 331
    x_run code' 331
    x_run code' 331
    rotate_left
    · exact ownT.write
    rw [show Lanes.apply (tail, 0#64) (v + 256#64, 0#64) Lanes.lowQ = (tail, v + 256#64) from rfl]
    dsimp only
    have ringWrites : Changes [(e.node + 48#64, 16), (v + 296#64, 8), (tail + 48#64, 8)] heap
        (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap (e.node + 48#64) tail) (e.node + 56#64)
          (v + 256#64)) (v + 296#64) (e.node + 8#64)) (tail + 48#64) (e.node + 8#64)) := by region
    have back : readLE (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
          (e.node + 48#64) tail) (e.node + 56#64) (v + 256#64)) (v + 296#64) (e.node + 8#64))
          (tail + 48#64) (e.node + 8#64)) (e.node + 64#64) 1#64) (e.node + 48#64) 8 = tail := by
      x_fact
    have next' : readLE (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
          (e.node + 48#64) tail) (e.node + 56#64) (v + 256#64)) (v + 296#64) (e.node + 8#64))
          (tail + 48#64) (e.node + 8#64)) (e.node + 64#64) 1#64) (e.node + 56#64) 8 =
        v + 256#64 := by x_fact
    have low' : readLE (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
          (e.node + 48#64) tail) (e.node + 56#64) (v + 256#64)) (v + 296#64) (e.node + 8#64))
          (tail + 48#64) (e.node + 8#64)) (e.node + 64#64) 1#64) (v + 296#64) 8 =
        e.node + 8#64 := by x_fact
    have here : readLE (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
          (e.node + 48#64) tail) (e.node + 56#64) (v + 256#64)) (v + 296#64) (e.node + 8#64))
          (tail + 48#64) (e.node + 8#64)) (e.node + 64#64) 1#64) (tail + 48#64) 8 =
        e.node + 8#64 := by x_fact
    have flagNow : readLE (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
          (e.node + 48#64) tail) (e.node + 56#64) (v + 256#64)) (v + 296#64) (e.node + 8#64))
          (tail + 48#64) (e.node + 8#64)) (e.node + 64#64) 1#64) (e.node + 64#64) 1 = 1#64 := by
      x_fact
      decide
    generalize storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap (e.node + 48#64) tail)
      (e.node + 56#64) (v + 256#64)) (v + 296#64) (e.node + 8#64)) (tail + 48#64)
      (e.node + 8#64) = mid at ringWrites back next' low' here flagNow ⊢
    have still : Frozen (user p) heap mid := changes_frozen (p := user p) ringWrites (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨own.write.field 48 16 (by omega), object.write.field 296 8 (by omega),
        ownT.write⟩)
    have keptWord (a : Word) (n : Nat) (apart : ∀ q ∈ [(e.node + 48#64, 16), (v + 296#64, 8),
        (tail + 48#64, 8)], Apart q (a, n)) (fit : n ≤ 8) : readLE mid a n = readLE heap a n :=
      read_copied (changes_copy ringWrites apart)
    have flagMid : readLE mid (e.node + 64#64) 1 = 0#64 := (keptWord _ 1 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region, by region⟩) (by omega)).trans flags
    have sizeMid : readLE mid (e.node + 108#64) 4 = 0#64 := (keptWord _ 4 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region, by region⟩) (by omega)).trans size
    have all : Changes [(e.node + 64#64, 1), (e.node + 48#64, 16), (v + 296#64, 8),
        (tail + 48#64, 8)] heap (storeLE 1 mid (e.node + 64#64) 1#64) :=
      (ringWrites.parts (qs := [(e.node + 64#64, 1), (e.node + 48#64, 16), (v + 296#64, 8),
        (tail + 48#64, 8)]) fun q mem => ⟨q, List.mem_cons_of_mem _ mem, .refl⟩).trans
        ((show Changes [(e.node + 64#64, 1)] mid (storeLE 1 mid (e.node + 64#64) 1#64) by
          region).parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩))
    refine go [(e.node + 64#64, 1), (e.node + 48#64, 16), (v + 296#64, 8), (tail + 48#64, 8)]
      (z.ring ++ [e.node + 8#64]) _ _ mid all (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨.inl (part_slice (o := 64) (by omega)), .inl (part_slice (o := 48) (by omega)),
          .inr ⟨_, .head _, by region⟩, touch⟩)
      (set _ all (flagNow.trans rfl) back next' low' here) (frame.setting.frozen still) sizeMid
      (by x_fact) (.inl (by simp only [↓readPut]; exact flagMid))
      (by simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
        ite_eq_right (by decide : ¬(48 : Nat) = 2), ite_eq_right (by decide : ¬(48 : Nat) = 16),
        ite_eq_right (by decide : ¬(48 : Nat) = 17), ite_eq_right (by decide : ¬(48 : Nat) = 22),
        ite_eq_right (by decide : ¬(48 : Nat) = 23)] using df)
      (by x_keeps)

end BtcLean.Impl.ISA.X86.Chain
