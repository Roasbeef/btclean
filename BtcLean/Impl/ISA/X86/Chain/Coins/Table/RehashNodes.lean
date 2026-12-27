import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Rebuilt
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Release
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Relink
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Start

/-!
# A larger bucket array for a coin cache on x86-64

`_M_rehash` moves all entries of the table to a new array of buckets.

Checked claims:

* `leads_rehashNodes`: after the call the cache has the same entries and the new number of buckets.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape Entry changes_frozen rehashWork)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v b fs : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u : Nat → Word} {m heap : Memory}
  {es : List Entry} {f g : Flags}

set_option maxRecDepth 65536 in
/-- The function stores the new array and returns. -/
private theorem rehashEnd (site : CacheRehashSite p lib H v s n fs r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinked p lib H fs v s b n name r m es u heap) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 227#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64RehashNodesBase, r, f, m, fs⟩
        (s.large ++ (r 4 - 4248#64, 4248) :: rehashWork v s) fun _ out =>
          Rehashed p H v s n r m out) := by
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.cache.object
  have stack := site.stack
  have link := site.link
  have top := site.top
  have df := site.df
  have objectOff := site.off _ (.head _)
  have finish := fun out => now.cache (out := out) site named
  obtain ⟨setting, u3, u4, forward, ⟨back, s15, s14, s13, s12, s5, s3, sg⟩, -, -, -, -, -, -, u5,
    u12⟩ := now
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .rehashNodes
  have start := fun _ : Unit => setting
  x_run code' 235
  refine leads_pause (known := fun out => Changes [(v + 392#64, 16)] heap out ∧
    readLE out (v + 392#64) 8 = b ∧ readLE out (v + 400#64) 8 = BitVec.ofNat 64 n)
    ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro out ⟨changes, array, count⟩
  have result := finish out changes array count
  have still : Frozen (user p) heap out := changes_frozen (p := user p) changes
    (by simpa using by region)
  have code' := ((start ()).frozen still).code .rehashNodes
  x_run code'
  x_run code'
  exact handed_back rfl (by x_fact) (by x_keeps) (by x_fact) result.2.keeps result

/-- `_M_rehash` for the cache at `v`. The table is the first argument and the number of buckets
the second one. -/
theorem leads_rehashNodes (site : CacheRehashSite p lib H v s n fs r m) :
    Leads p lib ⟨coreAMD64RehashNodesBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64RehashNodesBase, r, f, m, fs⟩
        (s.large ++ (r 4 - 4248#64, 4248) :: rehashWork v s) fun _ out =>
          Rehashed p H v s n r m out) := by
  obtain ⟨name, named⟩ := site.cache.named
  refine (rehashStart (name := name) site).bind fun t hold => ?_
  obtain ⟨at_, fsb, ⟨b, now⟩, u15⟩ := hold
  obtain ⟨_, u, g, heap, _⟩ := t
  subst at_ fsb
  dsimp only at now u15
  refine (leads_relink site named now u15).bind fun t hold => ?_
  obtain ⟨at_, fsb, es, now⟩ := hold
  obtain ⟨_, w, g', out, _⟩ := t
  subst at_ fsb
  refine (rehashRelease site now).bind fun t hold => ?_
  obtain ⟨at_, fsb, now⟩ := hold
  obtain ⟨_, w', g'', last, _⟩ := t
  subst at_ fsb
  exact rehashEnd site named now

end BtcLean.Impl.ISA.X86.Chain
