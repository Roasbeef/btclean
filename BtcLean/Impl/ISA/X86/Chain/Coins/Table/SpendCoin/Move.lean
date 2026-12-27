import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLent
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.SpendCoin.Start

/-!
# `SpendCoin` moves the coin on x86-64

The function takes the bytes of the script off the memory counter and moves the coin to the object
of the caller.

Checked claims:

* `spendWrite`: the function copies the coin and leaves an empty script.
* `spendMove`: the function reaches the look at the flags. The caller has the coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheBelow CacheCoins CacheShape CoinBase CoinTaken Entry
  TempCoin ViewStep cacheRoom changes_copy changes_frozen copy_more copy_slice coinBlock stackBelow
  taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs x : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- The function writes the height and the coinbase bit in two steps: the bit into a byte, then
the other bits into the word of that byte. The word is the one of the entry. -/
private theorem origin_merged (m heap : Memory) (a x : Word) (old : BitVec 32) (byte : Word)
    (same : byte = (((old &&& 4294967294#32 ||| (readLE heap x 1).setWidth 32 &&& 1#32).setWidth
      64).setWidth 8).setWidth 64) :
    (((readLE (storeLE 1 m a byte) a 4).setWidth 32 &&& 1#32 |||
      (readLE heap x 4).setWidth 32 &&& 4294967294#32).setWidth 64) = readLE heap x 4 := by
  have stored : (readLE (storeLE 1 m a byte) a 4).getLsbD 0 = byte.getLsbD 0 := by
    rw [readLE_bit _ _ (show 4 ≤ 8 by omega)]
    simp [storeLE, show (0 / 8 : Nat) = 0 from rfl]
  have first : byte.getLsbD 0 = (readLE heap x 4).getLsbD 0 := by
    rw [same, readLE_bit _ _ (show 4 ≤ 8 by omega)]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      readLE_bit _ _ (show 1 ≤ 8 by omega)]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases zero : i = 0
  · subst zero
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, stored, first]
    simp
  by_cases low : i < 32
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and]
    revert zero
    interval_cases i <;> simp
  · simp [BitVec.getLsbD_setWidth, readLE_bit, low]

set_option maxRecDepth 65536 in
/-- The machine code from the counter to the flags. -/
theorem spendWrite (frame : SpendFrame p lib H v fs r u m heap) (u3 : u 3 = x)
    (own : Owned (reads p) (writes p) 8 (x, 120))
    (object : Owned (reads p) (writes p) 8 (r 2, 48))
    (cache : Owned (reads p) (writes p) 8 (v, 456)) (one : Apart (v, 456) (x, 120))
    (two : Apart (r 2, 48) (v, 456)) (three : Apart (r 2, 48) (x, 120))
    (empty : readLE heap (r 2 + 36#64) 4 = 0#64) :
    Leads p lib ⟨coreAMD64SpendCoinBase + 68#64, u, g, heap, fs⟩
      (Reached (coreAMD64SpendCoinBase + 179#64) fs fun q out => CoinTaken (r 2) x v heap out ∧
        Keeps [3, 4, 5, 12, 13, 14, 15, 48] q u) := by
  have u5 := frame.u5
  have u12 := frame.u12
  have live := frame.setting.host.live (a := r 2) (by have := object.toShown; region)
  have code' := frame.setting.code .spendCoin
  x_run code' 179
  rw [ite_eq_right live]
  x_run code' 179
  x_run code' 179
  have half : ((readLE heap (x + 88#64) 8 >>> 0).setWidth 32).setWidth 64 =
      readLE heap (x + 88#64) 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth,
      readLE_bit heap _ (show 8 ≤ 8 by omega), readLE_bit heap _ (show 4 ≤ 8 by omega)]
    by_cases low : i < 32
    · simp [low, hi]
    · simp [low]
  refine leads_pause (known := fun out =>
    Changes [(r 2, 48), (v + 448#64, 8), (x + 72#64, 48)] heap out ∧
    readLE out (r 2) 8 = readLE heap (x + 72#64) 8 ∧
    readLE out (r 2 + 8#64) 8 = readLE heap (x + 80#64) 8 ∧
    readLE out (r 2 + 16#64) 4 = readLE heap (x + 88#64) 4 ∧
    readLE out (r 2 + 20#64) 8 = readLE heap (x + 92#64) 8 ∧
    readLE out (r 2 + 28#64) 8 = readLE heap (x + 100#64) 8 ∧
    readLE out (r 2 + 36#64) 4 = readLE heap (x + 108#64) 4 ∧
    readLE out (r 2 + 40#64) 4 = readLE heap (x + 112#64) 4 ∧
    readLE out (x + 108#64) 4 = 0#64) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
    · exact half
    · rw [BitVec.ushiftRight_zero]
      exact readLE_half heap _
    · rw [origin_merged _ heap (r 2 + 40#64) (x + 112#64) _ _ rfl]
      exact readLE_half heap _
    · decide
  rintro out ⟨changes, c1, c2, c3, c4, c5, c6, origin, size⟩
  have copy : Copy heap out (r 2) (x + 72#64) 40 := by
    have first : Copy heap out (r 2) (x + 72#64) 0 := fun i lt => absurd lt (Nat.not_lt_zero i)
    have first := copy_more (k := 8) first (by simpa using c1)
    have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c2)
    have first := copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c3)
    have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c4)
    have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c5)
    exact copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c6)
  exact reached ⟨⟨changes, copy, origin, size⟩, by x_keeps⟩

/-- The caller has the coin of the entry `e`. -/
def SpendMoved (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (v fs : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (k : Nat)
    (r u : Nat → Word) (m heap : Memory) : Prop :=
  SpendFrame p lib H v fs r u m heap ∧ ∃ z G' xs e ys d, z.entries = xs ++ e :: ys ∧ e.key = o ∧
    u 3 = e.node ∧ CacheCoins z coins under ∧ readLE heap (e.node + 108#64) 4 = 0#64 ∧
    TempCoin (user p) H (r 2) c d heap ∧
    CacheAt (user p) H v (z.renewed (xs ++ e.lend :: ys) z.ring) heap ∧
    CacheBelow (user p) H coreAMD64CacheSlots B v w under ((z.renewed
      (xs ++ e.lend :: ys) z.ring).ranges v) G' heap ∧
    ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 176), (r 2, 48)] (B.cost + 7) m
      ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G' ++ coinBlock d c) heap ∧
    ∀ b ∈ coinBlock d c, ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G', Apart f b

set_option maxRecDepth 65536 in
/-- The function moves the coin. -/
theorem spendMove (site : TakeSite p lib H B v coins s w under G o c k fs r m)
    (now : SpendStarted p lib H B v fs coins s w under G o c k r u m heap) :
    Leads p lib ⟨coreAMD64SpendCoinBase + 44#64, u, g, heap, fs⟩
      (Reached (coreAMD64SpendCoinBase + 179#64) fs
        fun q out => SpendMoved p lib H B v fs coins s w under G o c k r q m out) := by
  obtain ⟨frame, z, G', xs, e, ys, order, key, some, u0, holds, step⟩ := now
  have offA : ∀ f ∈ s.ranges v ++ G, Apart f (r 2, 48) := fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  have cache := holds.cache
  have at_ : e ∈ z.entries := order ▸ by simp
  have entry := (cache.entries e at_).own
  change Owned (reads p) (writes p) 8 (e.node, 120) at entry
  have node := cache.node_object at_
  obtain ⟨taken, off⟩ := step.stays site.objectTaken offA
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken site.off
  have empty : readLE heap (r 2 + 36#64) 4 = 0#64 :=
    (read_copied (copy_slice (step.copy site.objectTaken fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.apart q (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (site.apart _ (List.mem_append_right _ (.head _))).mono (.head (by omega)))
      (o := 36) (k := 4) (by omega))).trans site.empty
  have offC : ∀ f ∈ z.ranges v, Apart (r 2, 48) f := fun f mem =>
    (off f (List.mem_append_left _ mem)).symm
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have live := frame.setting.host.live (a := e.node) (by have := entry.toShown; region)
  have code' := frame.setting.code .spendCoin
  have go (q : Nat → Word) (g' : Flags) (q3 : q 3 = e.node)
      (kept : Keeps [4, 5, 12, 13, 14, 15, 48] q u) :
      Leads p lib ⟨coreAMD64SpendCoinBase + 68#64, q, g', heap, fs⟩ (Reached
        (coreAMD64SpendCoinBase + 179#64) fs
          fun q out => SpendMoved p lib H B v fs coins s w under G o c k r q m out) := by
    have keep {i : Nat} (mem : i ∈ [4, 5, 12, 13, 14, 15, 48]) : q i = u i := kept i mem
    have frame' : SpendFrame p lib H v fs r q m heap := frame.after .refl (fun _ _ => rfl)
      (by
        have := frame.df
        simpa only [Forward, keep (show 48 ∈ [4, 5, 12, 13, 14, 15, 48] by decide)] using this)
      (keep (by decide)) (keep (by decide)) (keep (by decide)) (keep (by decide))
      (keep (by decide))
    refine (spendWrite frame' q3 entry site.object object node (offC _ (.head _))
      (cache.node_off at_ offC) empty).bind fun t hold => ?_
    obtain ⟨at', fsb, move, same⟩ := hold
    obtain ⟨_, q', g'', out, seg⟩ := t
    change seg = fs at fsb
    subst at' fsb
    obtain ⟨d, moved, new, below, next, gap⟩ := holds.lend order some move site.object taken off
    have copy : Copy heap out (r 4 - 48#64) (r 4 - 48#64) 56 := by
      have part : Part (r 4 - 48#64, 56) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) :=
        (show Part (r 4 - 48#64, 56) (r 4 - 56#64, 64) by region).trans site.low.2.2
      refine next.copy (taken_part takenH part) (List.forall_mem_append.mpr
        ⟨fun f mem => (offH f mem).mono_right part, List.forall_mem_singleton.mpr ?_⟩)
      exact ((site.apart _ (List.mem_append_right _ (.head _))).mono part).symm
    have both := (step.parts (T := [stackBelow (r 4) (k + 176), (r 2, 48)])
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans next
      (List.forall_mem_singleton.mpr (.inl ⟨_, by simp, .refl⟩))
    have still (i : Nat) (mem : i ∈ [3, 4, 5, 12, 13, 14, 15, 48]) : q' i = q i := same i mem
    exact reached ⟨frame'.after next.still copy
      (by
        have := frame'.df
        simpa only [Forward, still 48 (by decide)] using this)
      (still 4 (by decide)) (still 5 (by decide)) (still 12 (by decide)) (still 14 (by decide))
      (still 15 (by decide)), z, G', xs, e, ys, d, order, key, (still 3 (by decide)).trans q3,
      holds.means, move.size, moved, new, below, both, gap⟩
  x_run code' 68
  rw [ite_eq_right live]
  x_run code' 68
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · x_run code' 68
    exact go _ _ (by x_fact) (by x_keeps)
  · exact go _ _ (by x_fact) (by x_keeps)

end BtcLean.Impl.ISA.X86.Chain
