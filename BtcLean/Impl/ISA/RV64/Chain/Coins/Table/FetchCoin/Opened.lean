import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode

/-!
# `FetchCoin` after the lookup

The function has saved its registers, it has computed the hash code of the outpoint, and it has
looked for the entry.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The registers and the frame between the lookup and the end. The arguments of the call were in
the registers `r`. -/
structure FetchOpened (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (o : OutPoint) (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r u heap
  /-- The cache. -/
  u8 : u 8 = v
  /-- The outpoint. -/
  u9 : u 9 = r 11
  /-- The bucket. -/
  u19 : u 19 = BitVec.ofNat 64 (s.bucketOf o)
  /-- The hash code. -/
  u20 : u 20 = outPointHash s.k0 s.k1 o
  /-- The guard. -/
  u21 : u 21 = cell
  /-- The table. -/
  u22 : u 22 = v + 368#64

end BtcLean.Impl.ISA.RV64.Chain
