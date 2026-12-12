import BtcLean.Impl.Btcd.RiscV.Heap

/-!
  # Stores to a frame disjoint from linked code

  Checked claims:
  * Storing a field of a disjoint frame preserves the mapped image.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV

/-- A store within a disjoint frame preserves every byte of a mapped symbol. -/
theorem mapped_store {base addr off v : Word} {size n : Nat} {m : Memory}
    {code : Array (BitVec 8)} (safe : DisjointRead base size addr code.size)
    (fits : off.toNat + n ≤ size) (mapped : Text.Mapped addr code m) :
    Text.Mapped addr code (storeLE n m (base + off) v) := by
  apply mapped.afterStore
  have field := safe.storeField off.toNat n fits
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at field
  exact field

end BtcLean.Impl.ISA
