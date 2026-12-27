import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Start
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
# The machine code that moves the coin into the cache

The compiler has made two copies of these instructions, one for each value of `possible_overwrite`.

Checked claims:

* `storeCopyOver`: the copy for a caller that allows that a coin is replaced.
* `storeCopyNew`: the copy for other callers. It also selects the new flags.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v x cell : Word}
  {r u : Nat → Word} {heap : Memory}

/-- The object at `x + 72` has the bytes of the object at `a`, which has no script now. The amount
was there before. -/
structure CoinStored (a x : Word) (m heap : Memory) : Prop where
  /-- What has changed. -/
  changes : Changes [(a + 36#64, 4), (x + 72#64, 48)] m heap
  /-- The amount and the script. -/
  copy : Copy m heap (x + 72#64) a 40
  /-- The height and the coinbase bit. -/
  origin : readLE heap (x + 112#64) 4 = readLE m (a + 40#64) 4
  /-- The old object has no script. -/
  size : readLE heap (a + 36#64) 4 = 0#64

/-- The registers that these instructions keep. -/
abbrev storeKept : List Nat := [2, 3, 4, 8, 9, 18, 20, 22, 23, 27]

/-- The pieces of the copy. -/
private theorem CoinStored.pieces {a : Word} {m heap : Memory}
    (h : Changes [(a + 36#64, 4), (x + 72#64, 48)] m heap ∧
      readLE heap (x + 72#64) 8 = readLE m a 8 ∧
      readLE heap (x + 80#64) 8 = readLE m (a + 8#64) 8 ∧
      readLE heap (x + 88#64) 8 = readLE m (a + 16#64) 8 ∧
      readLE heap (x + 96#64) 8 = readLE m (a + 24#64) 8 ∧
      readLE heap (x + 104#64) 4 = readLE m (a + 32#64) 4 ∧
      readLE heap (x + 108#64) 4 = readLE m (a + 36#64) 4 ∧
      readLE heap (x + 112#64) 4 = readLE m (a + 40#64) 4 ∧
      readLE heap (a + 36#64) 4 = 0#64) : CoinStored a x m heap := by
  obtain ⟨changes, c1, c2, c3, c4, c5, c6, last, size⟩ := h
  refine ⟨changes, ?_, last, size⟩
  have first : Copy m heap (x + 72#64) a 0 := fun i lt => absurd lt (Nat.not_lt_zero i)
  have first := copy_more (k := 8) first (by simpa using c1)
  have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c2)
  have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c3)
  have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c4)
  have first := copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c5)
  exact copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c6)

set_option maxRecDepth 65536 in
/-- The instructions for a caller that allows that a coin is replaced. -/
theorem storeCopyOver (setting : CoinSetting p lib H cell heap) (u8 : u 8 = x) (u9 : u 9 = r 12)
    (own : Owned p.readable p.writable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (r 12, 48)) (gap : Apart (r 12, 48) (x, 120))
    (value : readLE heap (x + 72#64) 8 = readLE heap (r 12) 8) :
    Leads p lib ⟨coreRV64AddCoinBase + 560#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 310#64)
      fun q out => CoinStored (r 12) x heap out ∧ q 14 = 1#64 ∧ Keeps storeKept q u) := by
  have code' := setting.code .addCoin
  clear setting
  rv_run code' 310
  refine leads_known (known := fun q => q 14 = 1#64 ∧ Keeps storeKept q u) ?_ ?_
  · exact ⟨by rv_fact, by rv_keeps⟩
  rintro q ⟨q14, kept⟩
  refine leads_pause (known := CoinStored (r 12) x heap) (.pieces ?_) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · exact low_signed _ _
    · exact low_signed _ _
    · exact code_moved _ _ _
    · rfl
  exact fun out stored => reached ⟨stored, q14, kept⟩

set_option maxRecDepth 65536 in
/-- The instructions for other callers. S3 tells whether the entry is not dirty. -/
theorem storeCopyNew (setting : CoinSetting p lib H cell heap) (u8 : u 8 = x) (u9 : u 9 = r 12)
    (own : Owned p.readable p.writable 8 (x, 120))
    (object : Owned p.readable p.writable 8 (r 12, 48)) (gap : Apart (r 12, 48) (x, 120))
    (value : readLE heap (x + 72#64) 8 = readLE heap (r 12) 8) :
    Leads p lib ⟨coreRV64AddCoinBase + 256#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 310#64)
      fun q out => CoinStored (r 12) x heap out ∧
        q 14 = (if u 19 = 0#64 then 1#64 else 3#64) ∧ Keeps storeKept q u) := by
  have code' := setting.code .addCoin
  have start := fun (out : Memory) (still : Frozen p heap out) => setting.frozen still
  clear setting
  rv_run code' 310
  refine leads_known (known := fun q => q 14 = 3#64 ∧ Keeps storeKept q u) ?_ ?_
  · exact ⟨by rv_fact, by rv_keeps⟩
  rintro q ⟨q14, kept⟩
  refine leads_pause (known := CoinStored (r 12) x heap) (.pieces ?_) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · exact low_signed _ _
    · exact low_signed _ _
    · exact code_moved _ _ _
    · rfl
  intro out stored
  have still : Frozen p heap out := changes_frozen stored.changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩)
  have code' := (start out still).code .addCoin
  by_cases zero : u 19 = 0#64
  · rw [ite_eq_left zero, ite_eq_left zero]
    rv_run code' 310
    exact reached ⟨stored, by rv_fact, by rv_keeps⟩
  · rw [ite_eq_right zero, ite_eq_right zero]
    exact reached ⟨stored, q14, kept⟩

end BtcLean.Impl.ISA.RV64.Chain
