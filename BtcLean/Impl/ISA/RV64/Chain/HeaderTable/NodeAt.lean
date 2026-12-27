import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.HashCode

/-!
  # A node of the hash table of all headers

  A node has 200 bytes: the address of the next node, the block hash, the index
  entry of 152 bytes and the hash code. The program changes the address while it
  adds nodes. It never writes the block hash and the hash code of a node in the
  table.

  Checked claims:
  * `NodeAt.frozen`: the description survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The node at `x` holds the block hash `k`. -/
structure NodeAt (p : Permissions) (x : Word) (k : Hash256) (m : Memory) : Prop where
  /-- The program may read the node. -/
  shown : Shown p.readable 8 (x, 200)
  /-- The program may change the address of the next node. -/
  next : Owned p.readable p.writable 8 (x, 8)
  /-- The place of the block hash. -/
  given : Given p 8 (x + 8#64, 32)
  /-- The block hash. -/
  name : Spells (x + 8#64) k.bytes m
  /-- The place of the hash code. -/
  tail : Given p 8 (x + 192#64, 8)
  /-- The hash code. -/
  code : readLE m (x + 192#64) 8 = hashCode k

variable {p : Permissions} {m heap : Memory} {x : Word} {k : Hash256}

/-- The node survives changes of writable bytes. -/
theorem NodeAt.frozen (h : NodeAt p x k m) (keep : Frozen p m heap) : NodeAt p x k heap := by
  refine { h with
    name := fun i lt => ?_
    code := (h.tail.first keep 8 (le_refl _)).trans h.code }
  have size : k.bytes.length = 32 := k.length_val
  exact (h.given.byte keep (by omega)).trans (h.name i lt)

end BtcLean.Impl.ISA.RV64.Chain
