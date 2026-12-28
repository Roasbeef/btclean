import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# `SetBestBlock` of a cache on x86-64

`SetBestBlock` writes the hash of the last block of the chain into the cache, at offset 17 of
the object.

Checked claims:

* `leads_setBestBlock`: the function copies the hash to these 32 bytes. Else it changes its frame
  only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since copy_more taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {r : Nat → Word} {f : Flags} {m m₀ : Memory}

set_option maxRecDepth 65536 in
/-- `SetBestBlock` returns after it has written the hash at RSI into the object at RDI. -/
theorem leads_setBestBlock (host : Host p lib fs)
    (code : Linked p CoreDisconnectAMD64.image m₀) (later : Frozen (user p) m₀ m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8)) (object : Owned (reads p) (writes p) 1 (r 7 + 17#64, 32))
    (hash : Shown (reads p) 1 (r 6, 32))
    (taken : H.Owned m (r 4 - 24#64) 32) (mine : H.Owned m (r 7 + 17#64) 32)
    (off : Apart (r 4 - 24#64, 32) (r 7 + 17#64, 32))
    (hashOff : Apart (r 4 - 24#64, 32) (r 6, 32)) (apart : Apart (r 7 + 17#64, 32) (r 6, 32)) :
    Leads p lib ⟨coreAMD64SetBestBlockBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64SetBestBlockBase, r, f, m, fs⟩
        [(r 7 + 17#64, 32), (r 4 - 24#64, 24)] fun _ heap =>
          Changes [(r 7 + 17#64, 32), (r 4 - 24#64, 24)] m heap ∧
            Copy m heap (r 7 + 17#64) (r 6) 32) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := (code.frozen later) .setBestBlock
  x_run code'
  x_run code'
  have frame : H.Owned m (r 4 - 24#64) 24 := taken_part taken (by region)
  set heap := Btcd.RiscV.storeLE 8 _ _ _ with heapIs
  have changes : Changes [(r 7 + 17#64, 32), (r 4 - 24#64, 24)] m heap := by
    rw [heapIs]
    region
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (Since.changes (H := H)
    changes (by simpa using ⟨mine, frame⟩)).keeps ⟨changes, ?_⟩
  have one : readLE heap (r 7 + 17#64) 8 = readLE m (r 6) 8 := by
    rw [heapIs]
    x_fact
  have two : readLE heap (r 7 + 17#64 + 8#64) 8 = readLE m (r 6 + 8#64) 8 := by
    rw [heapIs, show r 7 + 17#64 + 8#64 = r 7 + 25#64 by bv_omega]
    x_fact
  have three : readLE heap (r 7 + 17#64 + 16#64) 8 = readLE m (r 6 + 16#64) 8 := by
    rw [heapIs, show r 7 + 17#64 + 16#64 = r 7 + 33#64 by bv_omega]
    x_fact
  have four : readLE heap (r 7 + 17#64 + 24#64) 8 = readLE m (r 6 + 24#64) 8 := by
    rw [heapIs, show r 7 + 17#64 + 24#64 = r 7 + 41#64 by bv_omega]
    x_fact
  have step0 : Copy m heap (r 7 + 17#64) (r 6) 0 := fun i lt => absurd lt (Nat.not_lt_zero i)
  have step1 := copy_more step0 (k := 8) (by simpa using one)
  have step2 := copy_more step1 (k := 8) two
  have step3 := copy_more step2 (k := 8) three
  exact copy_more step3 (k := 8) four

end BtcLean.Impl.ISA.X86.Chain
