import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The hash code of a block hash in Core

  The index of all headers is a hash table. `BlockHasher` takes the first eight
  bytes of the block hash as the hash code.

  Checked claims:
  * `hashCode_read`: a load of eight bytes at a block hash gives its hash code.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The hash code of a block hash: its first eight bytes as a number. -/
def hashCode (k : Hash256) : Word :=
  readLE (fun x => (k.bytes.getD x.toNat 0).toBitVec) 0#64 8

variable {m : Memory} {a : Word} {k : Hash256}

/-- The first eight bytes in memory are the hash code. -/
theorem hashCode_read (h : Spells a k.bytes m) : readLE m a 8 = hashCode k := by
  have size : k.bytes.length = 32 := k.length_val
  refine read_copied fun i lt => ?_
  rw [show m (a + BitVec.ofNat 64 i) = _ from h i (by omega), BitVec.zero_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

end BtcLean.Impl.ISA.RV64.Chain
