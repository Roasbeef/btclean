import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # Hashes as keys of a Go map

  Checked claims:
  * `hashKey_injective`: different hashes have different keys.
  * `hashKey_at`: the key that btcd reads from the memory of a hash.
  * `mem_hashKeys`, `hashKeys_concat`: the keys of a list of hashes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The bytes of a hash in memory. -/
def hashKey (h : Hash256) : List (BitVec 8) := h.bytes.map UInt8.toBitVec

/-- Different hashes have different bytes. -/
theorem hashKey_injective : Function.Injective hashKey := fun _ _ eq =>
  Subtype.ext (List.map_injective_iff.mpr (fun _ _ => UInt8.toBitVec_inj.mp) eq)

/-- The key that btcd reads from a hash. -/
theorem hashKey_at {m : Memory} {a : Word} {h : Hash256} (bytes : Symbolic.Bytes m a h.bytes) :
    keyAt m a 32 = hashKey h := by
  refine List.ext_getElem (by simp [keyAt, hashKey, h.length_val]) fun j one two => ?_
  simp only [keyAt, hashKey, List.getElem_map, List.getElem_range]
  exact bytes j (by simpa [hashKey] using two)

/-- The set has the key of a hash only if the list has the hash. -/
theorem mem_hashKeys {h : Hash256} {l : List Hash256} :
    hashKey h ∈ (l.map hashKey).toFinset ↔ h ∈ l := by
  rw [List.mem_toFinset, List.mem_map_of_injective hashKey_injective]

/-- One more hash is one more key. -/
theorem hashKeys_concat {h : Hash256} {l : List Hash256} :
    ((l ++ [h]).map hashKey).toFinset = insert (hashKey h) (l.map hashKey).toFinset := by
  rw [List.map_append, List.toFinset_append, Finset.union_comm]
  rfl

end BtcLean.Impl.ISA.RV64.Go
