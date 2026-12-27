import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Frame

/-!
# The body of `FetchCoin` on x86-64

Between the lookup and the end, the function keeps the cache, the outpoint and its hash code in
registers that a call does not change.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape outPointHash)
open BtcLean.Impl.ISA.Symbolic

/-- The registers and the frame between the lookup and the end. -/
structure FetchOpened (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (o : OutPoint) (fs : Word) (r u : Nat → Word) (m heap : Memory) : Prop
    extends FetchFrame p lib H fs r u m heap where
  /-- The cache. -/
  u3 : u 3 = v
  /-- The outpoint. -/
  u12 : u 12 = r 6
  /-- The hash code. -/
  u13 : u 13 = outPointHash s.k0 s.k1 o
  /-- The table. -/
  u14 : u 14 = v + 368#64
  /-- The bucket. -/
  u15 : u 15 = BitVec.ofNat 64 (s.bucketOf o)

end BtcLean.Impl.ISA.X86.Chain
