import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # Comparing two byte strings in memory

  Checked claims:
  * `bytes_equal`: two ranges have the same bytes exactly if the two byte strings that
    they hold are equal.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {m : Memory}

/-- Two ranges are equal when they have the same bytes. -/
theorem bytes_equal {x y : Word} {xs ys : List UInt8} {n : Nat} (one : Symbolic.Bytes m x xs)
    (two : Symbolic.Bytes m y ys) (len : xs.length = n) (len' : ys.length = n) :
    (∀ i < n, m (x + BitVec.ofNat 64 i) = m (y + BitVec.ofNat 64 i)) ↔ xs = ys := by
  constructor
  · intro same
    refine List.ext_getElem (len.trans len'.symm) fun i lt lt' => UInt8.toBitVec_inj.mp ?_
    rw [← one i lt, ← two i lt', same i (len ▸ lt)]
  · rintro rfl i lt
    rw [one i (len.symm ▸ lt), two i (len.symm ▸ lt)]

end BtcLean.Impl.ISA.RV64.Chain
