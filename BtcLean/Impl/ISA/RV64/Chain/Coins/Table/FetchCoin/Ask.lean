import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAsked
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.New
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Settle

/-!
# `FetchCoin` asks the view below

The cache has a new entry without a coin. The function calls `GetCoin` of the view below, which
writes the coin into the entry.

Checked claims:

* `fetchAsk`: the function returns the entry with the coin, or it removes the entry again.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {k : Nat}
  {cell : Word} {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The question and the rest of the function. -/
theorem fetchAsk (gets : GetsCoins B k lib m)
    (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (absent : ∀ e ∈ s.entries, e.key ≠ o)
    (now : FetchAdded p lib H B cell v s w under G o r m u heap) :
    Leads p lib ⟨coreRV64FetchCoinBase + 136#64, u, heap⟩
      (FetchDone p H B v coins s w under G o k r m) := by
  obtain ⟨opened, slot, z, new⟩ := now
  obtain ⟨held, u8, u9, u19, u20, u21, u22⟩ := id opened
  generalize eq : u 18 = x at slot new
  have step := new.step
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken site.off
  obtain ⟨point, still⟩ := step.point site.point (site.still.imp id fun both => ⟨both.1,
    fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact site.pointOff.mono site.nearPart⟩)
  have inside : Entry.blank x o ∈ z.entries := new.order.mem_iff.mpr (.head _)
  obtain ⟨xs, ys, order⟩ := List.append_of_mem inside
  have rest : (xs ++ ys).Perm s.entries := by
    have := new.order
    rw [order] at this
    exact (List.perm_middle.symm.trans this).cons_inv
  have entry := new.cache.entries _ inside
  have own : Owned p.readable p.writable 8 (x, 120) := entry.own
  have cell' : Owned p.readable p.writable 8 (x + 72#64, 48) := by region
  have object := new.cache.object
  have base := new.base
  obtain ⟨shown, shown', word⟩ := B.virtual base
  have below := new.below
  have top := held.top
  have kept := held.kept
  have even := B.even
  have code' := held.setting.code .fetchCoin
  rv_run code'
  rw [show B.code &&& 18446744073709551614#64 = B.code from Symbolic.even_target _ even]
  refine leads_known (known := fun q => q 1 = coreRV64FetchCoinBase + 154#64 ∧
    q 2 = r 2 - 96#64 ∧ q 10 = w ∧ q 11 = r 11 ∧ q 12 = x + 72#64 ∧ Keeps [8, 18, 21, 22] q u ∧
    Keeps fetchSame q u) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q1, q2, q10, q11, q12, mine, same⟩
  have deep := site.deep
  have down : Part (stackBelow (r 2 - BitVec.ofNat 64 96) k) (stackBelow (r 2) (k + 96)) :=
    below_part (by omega)
  have cellIn : ∃ f ∈ z.ranges v, Part (x, 120) f := new.cache.cell_inside
    (CacheShape.range_mem inside)
  obtain ⟨f, fIn, fPart⟩ := cellIn
  have coinIn : Part (x + 72#64, 48) f := Part.trans (by region) fPart
  have ask : GetSite B k q under G o heap := {
    link := by rw [q1]; decide
    stack := by rw [q2]; exact below_owned site.stack (by omega) (by omega)
    stackTaken := by rw [q2]; exact taken_part takenH down
    off := fun g mem => by
      rw [q2]
      exact (site.off g (List.mem_append_right _ mem)).mono_right down
    view := by rw [q10]; exact base
    room := by
      obtain ⟨j, room⟩ := site.room
      have room := (step.through.room (j + B.cost) room).1
      rw [below] at room
      refine ⟨j + reserve (readLE heap (v + 400#64) 8).toNat, ?_⟩
      rw [q10]
      rwa [Nat.add_right_comm] at room
    point := by rw [q11]; exact point
    still := by
      rw [q11, q2, q12]
      refine still.imp id fun both => ⟨both.1, fun c mem => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with mem | rfl | rfl
      · exact both.2 c (by simp [mem])
      · exact (site.pointOff.mono down)
      · exact (both.2 f (by simp [fIn])).mono coinIn
    object := by rw [q12]; exact cell'
    objectTaken := by rw [q12]; exact taken_part entry.taken (part_slice (o := 72) (by omega))
    apart := by
      rw [q2, q12]
      refine List.forall_mem_append.mpr ⟨fun g mem => ?_, List.forall_mem_singleton.mpr ?_⟩
      · exact (new.apart f fIn g mem).symm.mono_right coinIn
      · exact ((offH f (by simp [fIn])).symm.mono down).mono_right coinIn
    empty := by
      rw [q12]
      exact entry.coin.resolve_left (by simp) }
  refine leads_get gets step.still ask held.setting.host.keep ?_
  intro q' out G' top' kept' frozen next base' got
  rw [q2] at top'
  rw [q10] at next base'
  rw [q2, q12] at next
  rw [q12] at got
  have offZ : ∀ f ∈ z.ranges v, Apart (stackBelow (r 2 - BitVec.ofNat 64 96) k) f := fun f mem =>
    (offH f (List.mem_append_left _ mem)).symm.mono down
  have copy : Copy heap out (r 2 - 96#64) (r 2 - 96#64) 96 := by
    have part : Part (r 2 - 96#64, 96) (stackBelow (r 2) (k + 96)) := below_head (by omega)
    refine next.copy (taken_part takenH part) (List.forall_mem_append.mpr ⟨fun g mem =>
      (site.off g (List.mem_append_right _ mem)).mono_right part, List.forall_mem_cons.mpr
        ⟨?_, List.forall_mem_singleton.mpr ?_⟩⟩)
    · have fits : (r 2 - BitVec.ofNat 64 (k + 96)).toNat + (k + 96) ≤ 2 ^ 64 := site.stack.write.1
      exact below_apart (by omega)
    · exact ((offH f (by simp [fIn])).mono coinIn).mono_right part
  have frame : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r q' out :=
    held.after frozen copy (top'.trans top.symm)
      fun i mem => (kept' i (by revert i; decide)).trans (same i mem)
  have w8 := (kept' 8 (by decide)).trans ((mine 8 (by decide)).trans u8)
  have w18 := (kept' 18 (by decide)).trans ((mine 18 (by decide)).trans eq)
  have w21 := (kept' 21 (by decide)).trans ((mine 21 (by decide)).trans u21)
  have w22 := (kept' 22 (by decide)).trans ((mine 22 (by decide)).trans u22)
  have slot' : readLE out (r 2 - 88#64) 8 = x := by rv_fact
  have whole {F : List (Word × Nat)} (last : ViewStep p H (cacheRoom B v) (z.ranges v ++ G)
      [stackBelow (r 2 - BitVec.ofNat 64 96) k] B.cost heap F out) :
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 96)] (B.cost + 7) m F
        out := by
    have all := (site.widen step).trans last (List.forall_mem_singleton.mpr
      (.inl ⟨_, List.mem_append_right _ (.head _), down⟩))
    rwa [Nat.add_comm 7] at all
  rw [q1]
  cases lookup : under.lookup o with
  | none =>
    rw [lookup] at got
    obtain ⟨zero, short, spread⟩ := got
    obtain ⟨cache, below, last⟩ := new.toCacheBelow.asked new.cache order rfl next frozen base'
      (y := ⟨x, o, none, 0#64, false, false, true⟩) (by simpa [Entry.blocks] using spread) offZ
      (by simp [Entry.blocks]) rfl rfl rfl rfl (.inl rfl)
    refine fetchNone site frame w8 w21 w22 cache below (whole last) rfl rfl ?_ rest new.whole absent
      lookup w18 zero
    rw [BitVec.add_assoc] at short
    exact short
  | some c =>
    rw [lookup] at got
    obtain ⟨some, d, coin, spread, gap⟩ := got
    obtain ⟨cache, below, last⟩ := new.toCacheBelow.asked new.cache order rfl next frozen base'
      (y := ⟨x, o, .some c, d, false, false, false⟩) (by simpa [Entry.blocks] using spread) offZ
      (by simpa [Entry.blocks] using gap) rfl rfl rfl rfl coin
    have means : CacheCoins (z.renewed (xs ++ ⟨x, o, .some c, d, false, false, false⟩ :: ys) z.ring)
        coins under := site.holds.means.added (List.perm_middle.trans (rest.cons _)) new.whole rfl
      lookup.symm rfl absent
    exact fetchSome site frame w8 w21 slot' ⟨below, cache, means⟩ (whole last) rfl rfl rfl w18 some

end BtcLean.Impl.ISA.RV64.Chain
