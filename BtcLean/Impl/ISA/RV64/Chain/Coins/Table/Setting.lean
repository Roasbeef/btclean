import BtcLean.Impl.ISA.RV64.Chain.Coins.AlignedLibrary
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.GrowthLibrary

/-!
# What the functions of a coin cache need

Checked claims:

* `CoinSetting.frozen`: the setting survives changes of writable bytes.
* `leads_keyHash`: a call of the hash function for an outpoint in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The code, the constants and the libraries of the functions of a coin cache. -/
structure CoinSetting (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreCoinsRV64.image m
  /-- The start words of the hash function. -/
  start : HashStart p m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- The allocator functions with an alignment. -/
  aligned : lib.Covers (alignedLibrary H)
  /-- `memcmp`. -/
  compare : lib.Covers (compareLibrary p)
  /-- The growth policy. -/
  growth : lib.Covers (growthLibrary p)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {m heap : Memory}

/-- The setting survives changes of writable bytes. -/
theorem CoinSetting.frozen (h : CoinSetting p lib H cell m) (keep : Frozen p m heap) :
    CoinSetting p lib H cell heap :=
  { h with
    host := h.host.frozen keep
    code := h.code.frozen keep
    start := Constant.frozen h.start keep }

/-- A call of the hash function for the outpoint at A2. The caller has loaded the number of the
output into A3. -/
theorem leads_keyHash {r : Nat → Word} {o : OutPoint} (setting : CoinSetting p lib H cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 96#64, 96))
    (point : OutPointAt p (r 12) o m) (apart : Apart (r 2 - 96#64, 96) (r 12, 36))
    (vout : r 13 = BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (r 12 + 32#64) 4))) :
    Leads p lib ⟨coreRV64OutPointHashBase, r, m⟩
      (Returned ⟨coreRV64OutPointHashBase, r, m⟩ [(r 2 - 96#64, 96)] fun q _ =>
        q 10 = outPointHash (r 10) (r 11) o) := by
  have shown := point.shown
  refine leads_outPointHash setting.host setting.code setting.start
    ⟨link, stack, by region, point.txid, ?_, apart.mono_right (by region)⟩
  rw [vout, point.vout]
  simp

end BtcLean.Impl.ISA.RV64.Chain
