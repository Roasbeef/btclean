import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpendCoin.Site

/-!
# `SpendCoin` gets the entry

The function saves its registers and calls `FetchCoin`.

Checked claims:

* `spendStart`: the function reaches the test of the result with the entry of the coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {k : Nat} {cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The registers and the frame of `SpendCoin`. -/
structure SpendFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 64 56 spendSaves spendSame r u heap
  /-- The object of the caller. -/
  u9 : u 9 = r 12
  /-- The guard. -/
  u19 : u 19 = cell
  /-- The cache. -/
  u20 : u 20 = v

/-- `FetchCoin` has returned the entry `e` with the coin. -/
def SpendStarted (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (cell v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (k : Nat) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  SpendFrame p lib H cell v r u heap ∧ ∃ z G' xs e ys, z.entries = xs ++ e :: ys ∧ e.key = o ∧
    e.coin = some c ∧ u 10 = e.node ∧ CacheHolds p H coreRV64CacheSlots B v coins z w under G' heap
        ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 160)] (B.cost + 7) m
      (z.ranges v ++ G') heap

/-- The part of the stack for the frame. -/
theorem TakeSite.frame (site : TakeSite p lib H B v coins s w under G o c k cell r m) :
    Owned p.readable p.writable 16 (r 2 - 64#64, 64) ∧
      Part (r 2 - 64#64, 64) (stackBelow (r 2) (k + 160)) := by
  have own := below_owned site.stack (i := 0) (j := 64) (by omega) (by have := site.round; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  exact ⟨own, below_head (a := r 2) (j := 64) (n := k + 160) (by omega)⟩

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem spendStart (gets : GetsCoins B k lib m)
    (site : TakeSite p lib H B v coins s w under G o c k cell r m) :
    Leads p lib ⟨coreRV64SpendCoinBase, r, m⟩ (Reached (coreRV64SpendCoinBase + 40#64)
      (SpendStarted p lib H B cell v coins s w under G o c k r m)) := by
  obtain ⟨stack, part⟩ := site.frame
  have setting := site.setting
  have view := site.view
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have start := fun (out : Memory) (still : Frozen p m out) => setting.frozen still
  have later : ∀ out, Frozen p m out → GetsCoins B k lib out := fun _ still => gets.frozen still
  clear gets
  have code' := setting.code .spendCoin
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64SpendCoinBase + 40#64 ∧
    q 2 = r 2 - 64#64 ∧ q 9 = r 12 ∧ q 10 = v ∧ q 11 = r 11 ∧ q 19 = cell ∧ q 20 = v ∧
    Keeps spendSame q r) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q1, q2, q9, q10, q11, q19, q20, same⟩
  refine leads_pause (known := fun out => Changes [(r 2 - 64#64, 64)] m out ∧
    SavedAt r out spendSaves ∧ readLE out (r 2 - 56#64) 8 = readLE m cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro heap ⟨all, saved, sg⟩
  have off := fun f mem => ((site.off f mem).mono_right part).symm
  have takenF := taken_part site.stackTaken part
  obtain ⟨holds, first⟩ := site.holds.quiet all takenF stack.write off
  have first' : ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 160)] 0 m
      (s.ranges v ++ G) heap := first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  obtain ⟨point, still⟩ := first'.point site.point site.still
  have setting' := start heap first.still
  have low : Part (stackBelow (r 2 - BitVec.ofNat 64 64) (k + 96)) (stackBelow (r 2) (k + 160)) :=
    below_part (by omega)
  obtain ⟨takenH, offH⟩ := first'.stays site.stackTaken site.off
  have round := site.round
  have inner : FetchSite p lib H B v coins s w under G o k cell q heap := {
    setting := setting'
    link := by rw [q1]; decide
    stack := by rw [q2]; exact below_owned site.stack (by omega) (by omega)
    stackTaken := by rw [q2]; exact taken_part takenH low
    deep := site.deep
    round := round
    holds := holds
    off := fun f mem => by rw [q2]; exact (site.off f mem).mono_right low
    view := q10
    point := by rw [q11]; exact point
    still := by
      rw [q11, q2]
      refine still.imp id fun both => ⟨both.1, fun c mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 c (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono low
    room := site.room.imp fun j room => first.through.room _ room }
  refine leads_handed (leads_fetchCoin (later heap first.still) inner) setting'.host.keep ?_
  rintro t out top' kept' - ⟨z, G', holds', next, found⟩ frozen
  rw [q2] at top' next
  have means := holds'.means.here
  rcases found with ⟨-, none⟩ | ⟨e, mem, key, t10⟩
  · rw [site.found] at none
    simp at none
  obtain ⟨xs, ys, order⟩ := List.append_of_mem mem
  have copy : Copy heap out (r 2 - 64#64) (r 2 - 64#64) 64 := by
    have fits : (r 2 - BitVec.ofNat 64 (k + 160)).toNat + (k + 160) ≤ 2 ^ 64 := site.stack.write.1
    refine next.copy (taken_part takenH part) (List.forall_mem_append.mpr
      ⟨fun f mem => (site.off f mem).mono_right part, List.forall_mem_singleton.mpr ?_⟩)
    exact below_apart (by omega)
  have frame : FrameHeld p lib H cell 64 56 spendSaves spendSame r t out := by
    refine FrameHeld.after (u := q) ⟨setting', q2, same, saved, ?_⟩ frozen copy (top'.trans q2.symm)
      fun i mem => kept' i (by revert i; decide)
    exact sg.trans (read_copied (fixed_copy first.still guardFixed)).symm
  have all' := first'.trans next (List.forall_mem_singleton.mpr
    (.inl ⟨_, List.mem_append_right _ (.head _), low⟩))
  rw [Nat.zero_add] at all'
  rw [q1]
  exact reached ⟨⟨frame, (kept' 9 (by decide)).trans q9, (kept' 19 (by decide)).trans q19,
    (kept' 20 (by decide)).trans q20⟩, z, G', xs, e, ys, order, key,
    (means e mem).symm.trans (key ▸ site.found), t10, holds', all'⟩

end BtcLean.Impl.ISA.RV64.Chain
