import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FindFrame

/-!
# The walk through a bucket of a coin cache on x86-64

The lookup holds the address of an entry and of the word that leads to it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape)

/-- The function is at the entry with the node `x`. The word at `l` leads to it. -/
structure FindWalk (p : Permissions) (fs v : Word) (s : CacheShape) (o : OutPoint)
    (r : Nat → Word) (l x : Word) (u : Nat → Word) (m heap : Memory) : Prop
    extends FindFrame p fs r u m heap where
  /-- The word that leads to the node. -/
  u1 : u 1 = l
  /-- The node. -/
  u3 : u 3 = x
  /-- The bucket. -/
  u5 : u 5 = BitVec.ofNat 64 (s.bucketOf o)
  /-- The outpoint. -/
  u12 : u 12 = r 2
  /-- The table. -/
  u14 : u 14 = v + 368#64

end BtcLean.Impl.ISA.X86.Chain
