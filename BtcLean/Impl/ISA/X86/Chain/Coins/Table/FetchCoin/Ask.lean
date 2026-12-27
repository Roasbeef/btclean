import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAsked
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable
import BtcLean.Impl.ISA.X86.Chain.Coins.GetCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.New
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Settle

/-!
# `FetchCoin` asks the view below on x86-64

The cache has a new entry without a coin. The function calls `GetCoin` of the view below, which
writes the coin into the entry.

Checked claims:

* `fetchAsk`: the function returns the entry with the coin, or it removes the entry again.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheCoins CacheHolds CacheShape CoinBase Entry
  GotCoin Since ViewStep below_apart below_head below_owned below_part cacheRoom changes_copy
  changes_frozen
  copy_head copy_slice copy_trans outPointHash part_slice reserve stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

private theorem byte_zero {x : Word} (h : (x.setWidth 8).setWidth 64 = 0#64) :
    x.setWidth 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod] at this ⊢
  omega

set_option maxRecDepth 65536 in
/-- The question and the rest of the function. -/
theorem fetchAsk (gets : GetsCoins B k lib fs m)
    (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (absent : ∀ e ∈ s.entries, e.key ≠ o)
    (now : FetchAdded p lib H B v s w under G o fs r m u heap) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 227#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  obtain ⟨opened, z, new⟩ := now
  have frame := opened.toFetchFrame
  have u3 := opened.u3
  have u4 := frame.u4
  have u12 := opened.u12
  have u14 := opened.u14
  have df := frame.df
  have host := frame.setting.host
  have top := site.top
  have deep := site.deep
  generalize eq : u 5 = x at new
  have step := new.step
  have offS : ∀ g ∈ s.ranges v ++ G, Apart g (r 4 - 4472#64, 4472) := fun g mem =>
    (site.near.2.2 g mem).mono_right (.head (by omega))
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken site.off
  obtain ⟨point, still⟩ := step.point site.point (site.still.imp id fun both => ⟨both.1,
    fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact site.pointOff.mono (below_head (by omega))⟩)
  have inside : Entry.blank x o ∈ z.entries := new.order.mem_iff.mpr (.head _)
  obtain ⟨xs, ys, order⟩ := List.append_of_mem inside
  have rest : (xs ++ ys).Perm s.entries := by
    have := new.order
    rw [order] at this
    exact (List.perm_middle.symm.trans this).cons_inv
  have entry := new.cache.entries _ inside
  have own : Owned (reads p) (writes p) 8 (x, 120) := entry.own
  have cell : Owned (reads p) (writes p) 8 (x + 72#64, 48) := by region
  have object : Owned (reads p) (writes p) 8 (v, 456) := new.cache.object
  have base := new.base
  obtain ⟨shown, shown', word⟩ := B.virtual base
  replace shown : Shown (reads p) 8 (w, 8) := shown
  replace shown' : Shown (reads p) 8 (readLE heap w 8, 8) := shown'
  have stack := site.near.1
  have below : readLE heap (v + 8#64) 8 = w := new.below
  have target := site.target
  have code' := frame.setting.code .fetchCoin
  x_run code'
  have push : Changes [(r 4 - 112#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551504#64) 6951223#64) := by region
  have ret : readLE (storeLE 8 heap (r 4 + 18446744073709551504#64) 6951223#64)
      (r 4 - 112#64) 8 = 6951223#64 := by x_fact
  generalize storeLE 8 heap (r 4 + 18446744073709551504#64) 6951223#64 = mid at push ret ⊢
  rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega]
  have slotPart : Part (r 4 - 112#64, 8) (r 4 - BitVec.ofNat 64 (k + 112), k + 120) :=
    (show Part (r 4 - 112#64, 8) (r 4 - 4472#64, 4480) by region).trans site.nearPart
  have low : Part (r 4 - 112#64, 8) (stackBelow (r 4) (k + 112)) :=
    (show Part (r 4 - 112#64, 8) (r 4 - 4472#64, 4472) by region).trans
      (below_head (a := r 4) (j := 4472) (by omega))
  have own' : H.Owned heap (r 4 - 112#64) 8 := taken_part takenH slotPart
  have gap : ∀ g ∈ z.ranges v ++ G, Apart (r 4 - 112#64, 8) g := fun g mem =>
    (offH g mem).symm.mono slotPart
  have writable : RV64.Span (writes p) (r 4 - 112#64) 8 := by
    have := site.near.1.write.field 4360 8 (by omega)
    rwa [show r 4 - 4472#64 + BitVec.ofNat 64 4360 = r 4 - 112#64 by
      rw [show BitVec.ofNat 64 4360 = 4360#64 from rfl]
      bv_omega] at this
  obtain ⟨cache, belowMid, pushed⟩ := new.toCacheBelow.beside new.cache push own' writable gap
  have still' : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (List.forall_mem_singleton.mpr writable)
  have more := (Since.changes (H := H) push (List.forall_mem_singleton.mpr own')).plain
    (F := [])
  have takenM := more.owned (F := []) takenH (by simp)
  have part : Part (r 4 - 112#64 - BitVec.ofNat 64 k, k)
      (r 4 - BitVec.ofNat 64 (k + 112), k + 112) := by
    have := below_part (a := r 4) (i := 112) (j := k) (n := k + 112) (by omega)
    exact this
  have down : r 4 - 112#64 - BitVec.ofNat 64 k = r 4 - BitVec.ofNat 64 (k + 112) := by
    rw [BitVec.ofNat_add, show BitVec.ofNat 64 112 = 112#64 from rfl]
    generalize BitVec.ofNat 64 k = y
    bv_omega
  have whole : Part (r 4 - 112#64 - BitVec.ofNat 64 k, k + 8)
      (r 4 - BitVec.ofNat 64 (k + 112), k + 120) := by
    rw [down]
    exact .head (by omega)
  have under' : Part (r 4 - 112#64 - BitVec.ofNat 64 k, k + 8) (stackBelow (r 4) (k + 112)) := by
    rw [down]
    exact .head (by omega)
  have coinIn : Part (x + 72#64, 48) (x, 120) := by region
  obtain ⟨g', gIn, gPart⟩ : ∃ f ∈ z.ranges v, Part (x, 120) f :=
    new.cache.cell_inside (CacheShape.range_mem inside)
  have coinAt : Part (x + 72#64, 48) g' := coinIn.trans gPart
  have ask : GetSite B k
      (put (put (put (put (put (put u 13 (x + 8#64)) 7 w) 6 (r 6)) 4 (r 4 - 112#64)) 2 (x + 72#64))
        0 (readLE heap w 8)) under G o mid := by
    refine ⟨?link, ?df, ?stack, ?top, ?stackTaken, ?off, ?view, ?room, ?point, ?still, ?object,
      ?objectTaken, ?apart, ?empty⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack =>
      exact below_owned (p := user p) site.stack (i := 112) (j := k) (n := k + 112)
        (by omega) (by omega)
    case top =>
      have := site.near.1.toShown
      region
    case stackTaken => exact taken_part takenM whole
    case off => exact fun f mem => (site.off f (List.mem_append_right _ mem)).mono_right whole
    case view =>
      exact B.after base more still' (by
        intro q mem f inside
        rcases List.mem_append.mp mem with mem | mem
        · simp at mem
        · rw [List.mem_singleton.mp mem]
          exact gap f (List.mem_append_right _ inside))
    case room =>
      obtain ⟨j, room⟩ := site.room
      have room := (step.through.room (j + B.cost) room).1
      rw [below] at room
      refine ⟨j + reserve (readLE heap (v + 400#64) 8).toNat, ?_⟩
      refine B.room_after base more still' ?_ _ (by rwa [Nat.add_right_comm] at room)
      intro q mem f inside
      rcases List.mem_append.mp mem with mem | mem
      · simp at mem
      · rw [List.mem_singleton.mp mem]
        exact gap f (List.mem_append_right _ inside)
    case point =>
      exact point.copied (changes_copy push (List.forall_mem_singleton.mpr
        (site.pointOff.mono low)))
    case still =>
      refine still.imp id fun both => ⟨more.owned (F := []) both.1 (by simp), fun c mem => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with mem | rfl | rfl
      · exact both.2 c (by simp [mem])
      · exact site.pointOff.mono under'
      · exact (both.2 g' (by simp [gIn])).mono coinAt
    case object => exact cell
    case objectTaken =>
      exact more.owned (F := []) (taken_part entry.taken (part_slice (o := 72) (by omega)))
        (by simp)
    case apart =>
      refine List.forall_mem_append.mpr ⟨fun g mem => ?_, List.forall_mem_singleton.mpr ?_⟩
      · exact (new.apart g' gIn g mem).symm.mono_right coinAt
      · exact ((offH g' (List.mem_append_left _ gIn)).symm.mono whole).mono_right coinAt
    case empty =>
      have spent := entry.coin.resolve_left (by simp)
      have copy : Copy heap mid (x + 72#64) (x + 72#64) 48 := changes_copy push
        (List.forall_mem_singleton.mpr ((gap g' (List.mem_append_left _ gIn)).mono_right coinAt))
      exact ⟨(read_copied (copy_head copy (k := 8) (by omega))).trans spent.value,
        (read_copied (copy_slice copy (o := 36) (k := 4) (by omega))).trans spent.size⟩
  have later : Frozen (user p) m mid := step.still.trans still'
  refine leads_get gets later ask host.keep ?_
  intro q g1 out G' q4 kept df1 frozen through view got
  simp only [↓readPut] at q4 through view got ⊢
  rw [ret]
  have q3 : q 3 = v := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
  have q5 : q 5 = x := (kept 5 (by decide)).trans (by simp only [↓readPut]; try exact eq)
  have q14 : q 14 = v + 368#64 := (kept 14 (by decide)).trans
    (by simp only [↓readPut]; try exact u14)
  have offZ : ∀ g ∈ z.ranges v, Apart (r 4 - 112#64 - BitVec.ofNat 64 k, k) g := fun g mem =>
    (offH g (List.mem_append_left _ mem)).symm.mono ((Part.head (a := r 4 - 112#64 -
      BitVec.ofNat 64 k) (show k ≤ k + 8 by omega)).trans whole)
  have saved : Part (r 4 - 64#64, 72) (r 4 - BitVec.ofNat 64 (k + 112), k + 120) :=
    (show Part (r 4 - 64#64, 72) (r 4 - 4472#64, 4480) by region).trans site.nearPart
  have answer : Apart (r 4 - 112#64 - BitVec.ofNat 64 k, k) (r 4 - 64#64, 72) := by
    have fits : (r 4 - BitVec.ofNat 64 (k + 112)).toNat + (k + 112) ≤ 2 ^ 64 := site.stack.write.1
    have round := site.round
    exact (below_apart (a := r 4 - 112#64) (j := k) (n := 120) (by omega)).mono_right (by region)
  have kept1 : Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy push (List.forall_mem_singleton.mpr (by region))
  have kept2 : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine through.copy (more.owned (F := []) (taken_part takenH saved) (by simp))
      (List.forall_mem_append.mpr ⟨fun g mem =>
        (site.off g (List.mem_append_right _ mem)).mono_right saved, List.forall_mem_cons.mpr
          ⟨answer, List.forall_mem_singleton.mpr ?_⟩⟩)
    exact ((offH g' (List.mem_append_left _ gIn)).symm.mono saved).symm.mono coinAt
  have after : FetchFrame p lib H fs r q m out :=
    frame.after (still'.trans frozen) (copy_trans kept2 kept1) df1 (by rw [q4, u4]; bv_omega)
  have steps {F : List (Word × Nat)} (last : ViewStep (user p) H (cacheRoom B v) (z.ranges v ++ G)
      [(r 4 - 112#64 - BitVec.ofNat 64 k, k)] B.cost mid F out) :
      ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 4) (k + 112)]
        (B.cost + 7) m F out := by
    have near : Part (r 4 - 4472#64, 4472) (stackBelow (r 4) (k + 112)) :=
      below_head (a := r 4) (j := 4472) (by omega)
    have first := (step.trans pushed (List.forall_mem_singleton.mpr (.inl ⟨_,
      List.mem_append_right _ (.head _),
      (show Part (r 4 - 112#64, 8) (r 4 - 4472#64, 4472) by region)⟩))).parts
        (T := [stackBelow (r 4) (k + 112)])
        (List.forall_mem_singleton.mpr ⟨_, .head _, near⟩)
    have all := first.trans last (List.forall_mem_singleton.mpr (.inl ⟨_,
      List.mem_append_right _ (.head _), (show Part (r 4 - 112#64 - BitVec.ofNat 64 k, k)
        (stackBelow (r 4) (k + 112)) by
        rw [down]
        exact .head (by omega))⟩))
    rwa [show 7 + 0 + B.cost = B.cost + 7 by omega] at all
  cases lookup : under.lookup o with
  | none =>
    rw [lookup] at got
    obtain ⟨zero, short, spread⟩ := got
    obtain ⟨cache', below', last⟩ := belowMid.asked cache order rfl through frozen view
      (y := ⟨x, o, none, 0#64, false, false, true⟩) (by simpa [Entry.blocks] using spread) offZ
      (by simp [Entry.blocks]) rfl rfl rfl rfl (.inl rfl)
    refine fetchNone site after q5 q14 cache' below' (steps last) rfl rfl ?_ rest new.whole absent
      lookup (byte_zero zero)
    rw [BitVec.add_assoc] at short
    exact short
  | some c =>
    rw [lookup] at got
    obtain ⟨some, d, coin, spread, clear⟩ := got
    obtain ⟨cache', below', last⟩ := belowMid.asked cache order rfl through frozen view
      (y := ⟨x, o, .some c, d, false, false, false⟩) (by simpa [Entry.blocks] using spread) offZ
      (by simpa [Entry.blocks] using clear) rfl rfl rfl rfl coin
    have means : CacheCoins (z.renewed (xs ++ ⟨x, o, .some c, d, false, false, false⟩ :: ys) z.ring)
        coins under := site.holds.means.added (List.perm_middle.trans (rest.cons _)) new.whole rfl
      lookup.symm rfl absent
    exact fetchSome site after q3 q5 ⟨below', cache', means⟩ (steps last) rfl rfl rfl
      fun zero => some (by rw [zero]; rfl)

end BtcLean.Impl.ISA.X86.Chain
