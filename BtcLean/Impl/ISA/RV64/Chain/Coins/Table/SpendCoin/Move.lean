import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLent
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpendCoin.Start

/-!
# `SpendCoin` moves the coin

The function takes the bytes of the script off the memory counter and moves the coin to the object
of the caller.

Checked claims:

* `spendWrite`: the function copies the coin and leaves an empty script.
* `spendMove`: the function reaches the look at the flags. The caller has the coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s z : CacheShape} {G G' : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {k : Nat} {cell a x : Word} {r u : Nat → Word} {m heap out : Memory}

set_option maxRecDepth 65536 in
/-- The machine code from the counter to the flags. -/
theorem spendWrite (frame : SpendFrame p lib H cell v r u heap) (u8 : u 8 = x)
    (own : Owned p.readable p.writable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (r 12, 48))
    (cache : Owned p.readable p.writable 8 (v, 456)) (one : Apart (v, 456) (x, 120))
    (two : Apart (r 12, 48) (v, 456)) (three : Apart (r 12, 48) (x, 120))
    (empty : readLE heap (r 12 + 36#64) 4 = 0#64) :
    Leads p lib ⟨coreRV64SpendCoinBase + 56#64, u, heap⟩ (Reached (coreRV64SpendCoinBase + 140#64)
      fun q out => CoinTaken (r 12) x v heap out ∧ Keeps [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22,
        23, 24, 25, 26, 27] q u) := by
  obtain ⟨held, u9, u19, u20⟩ := frame
  have live := held.setting.host.live (a := r 12) (by have := object.toShown; region)
  have code' := held.setting.code .spendCoin
  clear held
  rv_run code' 140
  rw [ite_eq_right live]
  rv_run code' 140
  rv_run code' 140
  refine leads_pause (known := fun out =>
    Changes [(r 12, 48), (v + 448#64, 8), (x + 72#64, 48)] heap out ∧
    readLE out (r 12) 8 = readLE heap (x + 72#64) 8 ∧
    readLE out (r 12 + 8#64) 8 = readLE heap (x + 80#64) 8 ∧
    readLE out (r 12 + 16#64) 8 = readLE heap (x + 88#64) 8 ∧
    readLE out (r 12 + 24#64) 8 = readLE heap (x + 96#64) 8 ∧
    readLE out (r 12 + 32#64) 4 = readLE heap (x + 104#64) 4 ∧
    readLE out (r 12 + 36#64) 4 = readLE heap (x + 108#64) 4 ∧
    readLE out (r 12 + 40#64) 4 = readLE heap (x + 112#64) 4 ∧
    readLE out (x + 108#64) 4 = 0#64) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · exact low_signed _ _
    · exact low_signed _ _
    · exact code_moved _ _ _
    · rfl
  rintro out ⟨changes, c1, c2, c3, c4, c5, c6, last, size⟩
  have copy : Copy heap out (r 12) (x + 72#64) 40 := by
    have first : Copy heap out (r 12) (x + 72#64) 0 := fun i lt => absurd lt (Nat.not_lt_zero i)
    have first := copy_more (k := 8) first (by simpa using c1)
    have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c2)
    have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c3)
    have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c4)
    have first := copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c5)
    exact copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c6)
  exact reached ⟨⟨changes, copy, last, size⟩, by rv_keeps⟩

/-- The caller has the coin of the entry `e`. -/
def SpendMoved (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (cell v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (k : Nat) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  SpendFrame p lib H cell v r u heap ∧ ∃ z G' xs e ys d, z.entries = xs ++ e :: ys ∧ e.key = o ∧
    u 8 = e.node ∧ CacheCoins z coins under ∧ readLE heap (e.node + 108#64) 4 = 0#64 ∧
    TempCoin p H (r 12) c d heap ∧
    CacheAt p H v (z.renewed (xs ++ e.lend :: ys) z.ring) heap ∧
    CacheBelow p H coreRV64CacheSlots B v w under ((z.renewed
        (xs ++ e.lend :: ys) z.ring).ranges v) G' heap ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 160), (r 12, 48)]
      (B.cost + 7) m ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G' ++ coinBlock d c)
        heap ∧
    ∀ b ∈ coinBlock d c, ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G', Apart f b

set_option maxRecDepth 65536 in
/-- The function moves the coin. -/
theorem spendMove (site : TakeSite p lib H B v coins s w under G o c k cell r m)
    (now : SpendStarted p lib H B cell v coins s w under G o c k r m u heap) :
    Leads p lib ⟨coreRV64SpendCoinBase + 40#64, u, heap⟩ (Reached (coreRV64SpendCoinBase + 140#64)
      (SpendMoved p lib H B cell v coins s w under G o c k r m)) := by
  obtain ⟨frame, z, G', xs, e, ys, order, key, some, u10, holds, step⟩ := now
  have offA : ∀ f ∈ s.ranges v ++ G, Apart f (r 12, 48) := fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  have cache := holds.cache
  have at_ : e ∈ z.entries := order ▸ by simp
  have entry := (cache.entries e at_).own
  have node := cache.node_object at_
  obtain ⟨taken, off⟩ := step.stays site.objectTaken offA
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken site.off
  have part := site.frame.2
  have empty : readLE heap (r 12 + 36#64) 4 = 0#64 :=
    (read_copied (copy_slice (step.copy site.objectTaken site.apart) (o := 36) (k := 4)
      (by omega))).trans site.empty
  have offC : ∀ f ∈ z.ranges v, Apart (r 12, 48) f := fun f mem =>
    (off f (List.mem_append_left _ mem)).symm
  have live := frame.held.setting.host.live (a := e.node) (by have := entry.toShown; region)
  have go (q : Nat → Word) (q2 : q 2 = u 2) (q8 : q 8 = e.node)
      (kept : Keeps [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u) :
      Leads p lib ⟨coreRV64SpendCoinBase + 56#64, q, heap⟩ (Reached (coreRV64SpendCoinBase + 140#64)
        (SpendMoved p lib H B cell v coins s w under G o c k r m)) := by
    have frame' : SpendFrame p lib H cell v r q heap := ⟨frame.held.after .refl (fun _ _ => rfl) q2
      fun i mem => kept i (by revert i; decide), (kept 9 (by decide)).trans frame.u9,
      (kept 19 (by decide)).trans frame.u19, (kept 20 (by decide)).trans frame.u20⟩
    refine (spendWrite frame' q8 entry site.object cache.object node (offC _ (.head _))
      (cache.node_off at_ offC) empty).bind fun t hold => ?_
    obtain ⟨at', move, same⟩ := hold
    obtain ⟨_, q', out⟩ := t
    dsimp only at at' move same
    subst at'
    obtain ⟨d, moved, new, below, next, gap⟩ := holds.lend order some move site.object taken off
    have copy : Copy heap out (r 2 - 64#64) (r 2 - 64#64) 64 := by
      refine next.copy (taken_part takenH part) (List.forall_mem_append.mpr
        ⟨fun f mem => (offH f mem).mono_right part, List.forall_mem_singleton.mpr ?_⟩)
      exact ((site.apart _ (List.mem_append_right _ (.head _))).mono part).symm
    have both := (step.parts (T := [stackBelow (r 2) (k + 160), (r 12, 48)])
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans next
      (List.forall_mem_singleton.mpr (.inl ⟨_, by simp, .refl⟩))
    have keep {i : Nat} (mem : i ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) :
        q' i = q i := same i (by revert i; decide)
    exact reached ⟨⟨frame'.held.after next.still copy (keep (by decide))
      fun i mem => keep (by revert i; decide), (keep (by decide)).trans frame'.u9,
      (keep (by decide)).trans frame'.u19, (keep (by decide)).trans frame'.u20⟩, z, G', xs, e, ys,
      d, order, key, (keep (by decide)).trans q8, holds.means, move.size, moved, new, below, both,
      gap⟩
  have object := cache.object
  have u20 := frame.u20
  have top := frame.held.top
  have code' := frame.held.setting.code .spendCoin
  rv_run code' 56
  rw [ite_eq_right live]
  rv_run code' 56
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · rv_run code' 56
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · exact go _ (by rv_fact) (by rv_fact) (by rv_keeps)
    · rv_run code' 56
      exact go _ (by rv_fact) (by rv_fact) (by rv_keeps)
  · exact go _ (by rv_fact) (by rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
