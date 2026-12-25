import BtcLean.Impl.ISA.PieceCopy

/-!
  # Stores that change nothing

  Checked claims:
  * Storing the value that a word already has leaves the memory unchanged.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A store of the old value changes nothing. -/
theorem store_same {m : Memory} {a v : Word} (old : readLE m a 8 = v) :
    storeLE 8 m a v = m := by
  funext x
  by_cases inside : (x - a).toNat < 8
  · simp only [storeLE, ite_eq_left inside, ← old, readLE_byte m a (by decide) inside]
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · simp only [storeLE, ite_eq_right inside]

end BtcLean.Impl.ISA
