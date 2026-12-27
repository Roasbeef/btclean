import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.HashCode
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.ProbeFrame

/-!
  # The registers of the search in a bucket of the header table on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers during the walk. The node `y` is the current one and the word at `l`
leads to it. -/
structure Probing (h l cell : Word) (i : Nat) (k : Hash256) (y : Word) (r u : Nat → Word)
    (m heap : Memory) : Prop extends ProbeFrame cell r u m heap where
  /-- The node. -/
  u8 : u 8 = y
  /-- The word that leads to the node. -/
  u9 : u 9 = l
  /-- The table. -/
  u18 : u 18 = h
  /-- The bucket. -/
  u19 : u 19 = BitVec.ofNat 64 i
  /-- The hash code. -/
  u20 : u 20 = hashCode k
  /-- The block hash. -/
  u21 : u 21 = r 12

end BtcLean.Impl.ISA.RV64.Chain
