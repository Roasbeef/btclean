import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.X86.Chain.Coins.AlignedLibrary
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowthLibrary

/-!
# What the functions of a coin cache need on x86-64

Checked claims:

* `CoinSetting.frozen`: the setting survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code and the libraries of the functions of a coin cache. -/
structure CoinSetting (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code. -/
  code : Linked p CoreCoinsAMD64.image m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- The allocator functions with an alignment. -/
  aligned : lib.Covers (alignedLibrary (native H))
  /-- The growth policy. -/
  growth : lib.Covers (growthLibrary p)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m heap : Memory}

/-- The setting survives changes of writable bytes. -/
theorem CoinSetting.frozen (h : CoinSetting p lib H fs m) (keep : Frozen (user p) m heap) :
    CoinSetting p lib H fs heap :=
  { h with code := h.code.frozen keep }

/-- The first two virtual functions of the cache of the x86-64 program, `GetCoin` and
`HaveCoin`. -/
def coreAMD64CacheSlots : Word × Word := (coreAMD64CacheGetCoinBase, coreAMD64HaveCoinBase)

end BtcLean.Impl.ISA.X86.Chain
