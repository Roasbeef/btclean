import BtcLean.Impl.ISA.Ranges

/-!
  # Stores in another order

  Checked claims:
  * Two stores to ranges that do not overlap can change places.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)

/-- The order of stores to different ranges does not matter. -/
theorem store_swap {m : Memory} {a b v w : Word} {i j : Nat} (away : Apart (a, i) (b, j)) :
    storeLE i (storeLE j m b w) a v = storeLE j (storeLE i m a v) b w := by
  funext x
  simp only [storeLE]
  by_cases first : (x - a).toNat < i
  · have second : ¬(x - b).toNat < j := away x first
    simp only [first, second, ↓reduceIte]
  · simp only [first, ↓reduceIte]

end BtcLean.Impl.ISA
