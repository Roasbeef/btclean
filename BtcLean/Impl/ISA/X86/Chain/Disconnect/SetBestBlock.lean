import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# `SetBestBlock` of a cache on x86-64

`SetBestBlock` writes the hash of the last block of the chain into the cache, at offset 17 of
the object.

Checked claims:

* `leads_setBestBlock`: the function changes these 32 bytes and its frame, and no other byte.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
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
    (off : Apart (r 4 - 24#64, 32) (r 7 + 17#64, 32)) :
    Leads p lib ⟨coreAMD64SetBestBlockBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64SetBestBlockBase, r, f, m, fs⟩
        [(r 7 + 17#64, 32), (r 4 - 24#64, 24)] fun _ _ => True) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := (code.frozen later) .setBestBlock
  x_run code'
  x_run code'
  have frame : H.Owned m (r 4 - 24#64) 24 := taken_part taken (by region)
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (Since.changes (H := H)
    (S := [(r 7 + 17#64, 32), (r 4 - 24#64, 24)]) (by region)
    (by simpa using ⟨mine, frame⟩)).keeps trivial

end BtcLean.Impl.ISA.X86.Chain
