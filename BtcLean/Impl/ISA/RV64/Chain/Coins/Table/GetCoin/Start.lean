import BtcLean.Impl.ISA.RV64.Chain.Coins.GetCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheBase
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Frame

/-!
# `GetCoin` of a cache gets the entry

The function saves its registers and calls `FetchCoin`.

Checked claims:

* `giveStart`: the function reaches the test of the result with the entry of the outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {cell : Word}
  {r u : Nat → Word} {m heap : Memory}

/-- A call of `GetCoin` for a cache. -/
structure GiveSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (k : Nat) (cell : Word)
    (r : Nat → Word) (m : Memory) : Prop extends GetSite (cacheBase B) (k + 208) r coins F o m where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The functions of the table need this much. -/
  deep : 4352 ≤ k
  /-- The stack pointer stays aligned. -/
  round : k % 16 = 0

/-- `FetchCoin` has returned. -/
def GiveStarted (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (k : Nat) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  ∃ z w under G, CacheHolds p H coreRV64CacheSlots B (r 10) coins z w under G heap ∧
    ViewStep p H (cacheRoom B (r 10)) F [stackBelow (r 2) (k + 208)] (B.cost + 7) m
      (z.ranges (r 10) ++ G) heap ∧
    (u 10 = 0#64 ∧ coins.lookup o = none ∨ ∃ e ∈ z.entries, e.key = o ∧ u 10 = e.node)

/-- The part of the stack for the frame. -/
theorem GiveSite.frame (site : GiveSite p lib H B coins F o k cell r m) :
    Owned p.readable p.writable 16 (r 2 - 112#64, 112) ∧
      Part (r 2 - 112#64, 112) (stackBelow (r 2) (k + 208)) := by
  have own := below_owned site.stack (i := 0) (j := 112) (by omega) (by have := site.round; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  exact ⟨own, below_head (a := r 2) (j := 112) (n := k + 208) (by omega)⟩

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem giveStart (gets : GetsCoins B k lib m) (site : GiveSite p lib H B coins F o k cell r m) :
    Leads p lib ⟨coreRV64CacheGetCoinBase, r, m⟩ (Reached (coreRV64CacheGetCoinBase + 46#64)
      fun u heap => GiveFrame p lib H cell r u heap ∧
        GiveStarted p H B coins F o k r m u heap) := by
  obtain ⟨stack, part⟩ := site.frame
  have setting := site.setting
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have start := fun (out : Memory) (still : Frozen p m out) => setting.frozen still
  have later : ∀ out, Frozen p m out → GetsCoins B k lib out := fun _ still => gets.frozen still
  clear gets
  have code' := setting.code .cacheGetCoin
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64CacheGetCoinBase + 46#64 ∧
    q 2 = r 2 - 112#64 ∧ q 10 = r 10 ∧ q 11 = r 11 ∧ q 18 = r 12 ∧ q 23 = cell ∧
    Keeps giveSame q r) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q1, q2, q10, q11, q18, q23, same⟩
  refine leads_pause (known := fun out => Changes [(r 2 - 112#64, 112)] m out ∧
    SavedAt r out giveSaves ∧ readLE out (r 2 - 104#64) 8 = readLE m cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro heap ⟨all, saved, sg⟩
  obtain ⟨short, s, w, under, G, eq, view⟩ := site.view
  have siteOff := site.off
  have siteStill := site.still
  rw [eq] at siteOff siteStill ⊢
  have off := fun f mem => ((siteOff f mem).mono_right part).symm
  have takenF := taken_part site.stackTaken part
  obtain ⟨holds, first⟩ := view.quiet all takenF stack.write off
  have first' : ViewStep p H (cacheRoom B (r 10)) (s.ranges (r 10) ++ G)
      [stackBelow (r 2) (k + 208)] 0 m (s.ranges (r 10) ++ G) heap :=
    first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  obtain ⟨point, still⟩ := first'.point site.point (siteStill.imp id fun both =>
    ⟨both.1, fun q mem => both.2 q (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto)⟩)
  have setting' := start heap first.still
  have low : Part (stackBelow (r 2 - BitVec.ofNat 64 112) (k + 96)) (stackBelow (r 2) (k + 208)) :=
    below_part (by omega)
  obtain ⟨takenH, offH⟩ := first'.stays site.stackTaken siteOff
  have round := site.round
  have inner : FetchSite p lib H B (r 10) coins s w under G o k cell q heap := {
    setting := setting'
    link := by rw [q1]; decide
    stack := by rw [q2]; exact below_owned site.stack (by omega) (by omega)
    stackTaken := by rw [q2]; exact taken_part takenH low
    deep := site.deep
    round := round
    holds := holds
    off := fun f mem => by rw [q2]; exact (siteOff f mem).mono_right low
    view := q10
    point := by rw [q11]; exact point
    still := by
      rw [q11, q2]
      refine still.imp id fun both => ⟨both.1, fun c mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 c (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono low
    room := site.room.imp fun j room => cacheRoom_less (first.through.room _ room) }
  refine leads_handed (leads_fetchCoin (later heap first.still) inner) setting'.host.keep ?_
  rintro t out top' kept' - ⟨z, G', holds', next, found⟩ frozen
  rw [q2] at top' next
  have copy : Copy heap out (r 2 - 112#64) (r 2 - 112#64) 112 := by
    have fits : (r 2 - BitVec.ofNat 64 (k + 208)).toNat + (k + 208) ≤ 2 ^ 64 := site.stack.write.1
    refine next.copy (taken_part takenH part) (List.forall_mem_append.mpr
      ⟨fun f mem => (siteOff f mem).mono_right part, List.forall_mem_singleton.mpr ?_⟩)
    exact below_apart (by omega)
  have frame : FrameHeld p lib H cell 112 104 giveSaves giveSame r t out := by
    refine FrameHeld.after (u := q) ⟨setting', q2, same, saved, ?_⟩ frozen copy (top'.trans q2.symm)
      fun i mem => kept' i (by revert i; decide)
    exact sg.trans (read_copied (fixed_copy first.still guardFixed)).symm
  have all' := first'.trans next (List.forall_mem_singleton.mpr
    (.inl ⟨_, List.mem_append_right _ (.head _), low⟩))
  rw [Nat.zero_add] at all'
  rw [q1]
  exact reached ⟨⟨frame, (kept' 18 (by decide)).trans q18, (kept' 23 (by decide)).trans q23⟩,
    z, w, under, G', holds', all', found⟩

end BtcLean.Impl.ISA.RV64.Chain
