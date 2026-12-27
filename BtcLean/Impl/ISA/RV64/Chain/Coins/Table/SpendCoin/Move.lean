import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheEdited
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpendCoin.Start

/-!
# `SpendCoin` moves the coin

The function takes the bytes of the script off the memory counter and moves the coin to the object
of the caller.

Checked claims:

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

/-- The object at `a` has the bytes of the object at `x`, which has no script now. -/
structure CoinTaken (a x v : Word) (m heap : Memory) : Prop where
  /-- What has changed. -/
  changes : Changes [(a, 48), (v + 448#64, 8), (x + 72#64, 48)] m heap
  /-- The amount and the script. -/
  copy : Copy m heap a (x + 72#64) 40
  /-- The height and the coinbase bit. -/
  origin : readLE heap (a + 40#64) 4 = readLE m (x + 112#64) 4
  /-- The old object has no script. -/
  size : readLE heap (x + 108#64) 4 = 0#64

set_option maxRecDepth 65536 in
/-- The machine code from the counter to the flags. -/
theorem spendWrite (frame : SpendFrame p lib H cell v r u heap) (u8 : u 8 = x)
    (own : Owned p.readable p.writable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (r 12, 48)) (cache : Owned p.readable p.writable 8 (v, 456)) (one : Apart (v, 456) (x, 120))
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

end BtcLean.Impl.ISA.RV64.Chain
