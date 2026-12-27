import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Copied
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Ready
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.OriginWrite

/-!
# The copy of the coin into the entry on x86-64

The function copies the script and the code word from the object of the caller into the entry. It
has written the amount before. The compiler has this code two times, for the two ways to the copy.

Checked claims:

* `storeCopyOver`: the copy for an entry that can have a coin.
* `storeCopyNew`: the copy for an entry without a coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinStored copy_more)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {a x fs : Word}
  {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- The pieces of the copy. -/
private theorem stored_of_pieces
    (h : Changes [(a + 36#64, 4), (x + 72#64, 48)] m heap ∧
      readLE heap (x + 72#64) 8 = readLE m a 8 ∧
      readLE heap (x + 80#64) 8 = readLE m (a + 8#64) 8 ∧
      readLE heap (x + 88#64) 4 = readLE m (a + 16#64) 4 ∧
      readLE heap (x + 92#64) 8 = readLE m (a + 20#64) 8 ∧
      readLE heap (x + 100#64) 8 = readLE m (a + 28#64) 8 ∧
      readLE heap (x + 108#64) 4 = readLE m (a + 36#64) 4 ∧
      readLE heap (x + 112#64) 4 = readLE m (a + 40#64) 4 ∧
      readLE heap (a + 36#64) 4 = 0#64) : CoinStored a x m heap := by
  obtain ⟨changes, c1, c2, c3, c4, c5, c6, last, size⟩ := h
  refine ⟨changes, ?_, last, size⟩
  have first : Copy m heap (x + 72#64) a 0 := fun i lt => absurd lt (Nat.not_lt_zero i)
  have first := copy_more (k := 8) first (by simpa using c1)
  have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c2)
  have first := copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c3)
  have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c4)
  have first := copy_more (k := 8) first (by rw [BitVec.add_assoc]; exact c5)
  exact copy_more (k := 4) first (by rw [BitVec.add_assoc]; exact c6)

/-- The registers that these instructions keep. -/
abbrev copyKept : List Nat := [3, 4, 5, 12, 14, 48]

set_option maxRecDepth 65536 in
/-- The copy for an entry that can have a coin. -/
theorem storeCopyOver (setting : CoinSetting p lib H fs heap) (u3 : u 3 = x) (u5 : u 5 = a)
    (own : Owned (reads p) (writes p) 8 (x, 120))
    (object : Owned (reads p) (writes p) 8 (a, 48)) (gap : Apart (a, 48) (x, 120))
    (value : readLE heap (x + 72#64) 8 = readLE heap a 8) :
    Leads p lib ⟨coreAMD64AddCoinBase + 343#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 742#64) fs fun q out =>
        CoinStored a x heap out ∧ q 2 = 1#64 ∧ Keeps copyKept q u) := by
  have code' := setting.code .addCoin
  clear setting
  have half (y : Word) : ((readLE heap y 8 >>> 0).setWidth 32).setWidth 64 =
      readLE heap y 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth,
      readLE_bit heap _ (show 8 ≤ 8 by omega), readLE_bit heap _ (show 4 ≤ 8 by omega)]
    by_cases low : i < 32
    · simp [low, hi]
    · simp [low]
  x_run code' 742
  refine leads_pause (known := CoinStored a x heap) (stored_of_pieces ?_) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
    · exact half _
    · rw [BitVec.ushiftRight_zero]
      exact readLE_half heap _
    · rw [origin_merged _ heap (x + 112#64) (a + 40#64) _ _ rfl]
      exact readLE_half heap _
    · decide
  exact fun out stored => reached ⟨stored, by x_fact, by x_keeps⟩

set_option maxRecDepth 65536 in
/-- The copy for an entry without a coin. R14B tells whether the entry is not dirty. -/
theorem storeCopyNew (setting : CoinSetting p lib H fs heap) (u3 : u 3 = x) (u5 : u 5 = a)
    (own : Owned (reads p) (writes p) 8 (x, 120))
    (object : Owned (reads p) (writes p) 8 (a, 48)) (gap : Apart (a, 48) (x, 120))
    (value : readLE heap (x + 72#64) 8 = readLE heap a 8) :
    Leads p lib ⟨coreAMD64AddCoinBase + 661#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 742#64) fs fun q out => CoinStored a x heap out ∧
        q 2 = (if (u 14).setWidth 8 = 0#8 then 1#64 else 3#64) ∧ Keeps copyKept q u) := by
  have code' := setting.code .addCoin
  clear setting
  have half (y : Word) : ((readLE heap y 8 >>> 0).setWidth 32).setWidth 64 =
      readLE heap y 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth,
      readLE_bit heap _ (show 8 ≤ 8 by omega), readLE_bit heap _ (show 4 ≤ 8 by omega)]
    by_cases low : i < 32
    · simp [low, hi]
    · simp [low]
  x_run code' 742
  refine leads_branch (fun clean => ?_) fun dirty => ?_
  · x_run code' 742
    refine leads_pause (known := CoinStored a x heap) (stored_of_pieces ?_) ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
      · exact half _
      · rw [BitVec.ushiftRight_zero]
        exact readLE_half heap _
      · rw [origin_merged _ heap (x + 112#64) (a + 40#64) _ _ rfl]
        exact readLE_half heap _
      · decide
    exact fun out stored => reached ⟨stored, by rw [ite_eq_left clean]; x_fact, by x_keeps⟩
  · refine leads_pause (known := CoinStored a x heap) (stored_of_pieces ?_) ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
      · exact half _
      · rw [BitVec.ushiftRight_zero]
        exact readLE_half heap _
      · rw [origin_merged _ heap (x + 112#64) (a + 40#64) _ _ rfl]
        exact readLE_half heap _
      · decide
    exact fun out stored => reached ⟨stored, by rw [ite_eq_right dirty]; x_fact, by x_keeps⟩

end BtcLean.Impl.ISA.X86.Chain
