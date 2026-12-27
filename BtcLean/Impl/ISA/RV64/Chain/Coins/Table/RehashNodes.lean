import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Rebuilt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Release
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relink
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Start

/-!
# A larger bucket array for a coin cache on RV64

`_M_rehash` moves all entries of the table to a new array of buckets.

Checked claims:

* `leads_rehashNodes`: after the call the cache has the same entries and the new number of buckets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {es : List Entry}

set_option maxRecDepth 65536 in
/-- The function stores the new array and returns. -/
private theorem rehashEnd (site : CacheRehashSite p lib H v s n cell r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinked p lib H cell v s b n name r m es u heap) :
    Leads p lib ⟨coreRV64RehashNodesBase + 174#64, u, heap⟩
      (Handed H ⟨coreRV64RehashNodesBase, r, m⟩
        (s.large ++ (r 2 - 4256#64, 4256) :: rehashWork v s) fun _ out =>
          Rehashed p H v s n r m out) := by
  have object := site.cache.object
  have stack := site.stack
  have link := site.link
  have objectOff := site.off _ (.head _)
  have finish := fun out => now.cache (out := out) site named
  obtain ⟨held, -, -, -, -, -, -, u18, u19, u20, u23⟩ := now
  have code' := held.setting.code .rehashNodes
  rv_run code' 182
  refine leads_pause (known := fun out => Changes [(v + 392#64, 16)] heap out ∧
    readLE out (v + 392#64) 8 = b ∧ readLE out (v + 400#64) 8 = BitVec.ofNat 64 n) ?_ ?_
  · refine ⟨by region, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, array, count⟩
  have result := finish out changes array count
  have still : Frozen p heap out := changes_frozen changes (by simpa using by region)
  have next := held.after (w := u) still (changes_copy changes (by simpa using by region)) rfl
    fun _ _ => rfl
  obtain ⟨setting, u2, kept, saved, sg⟩ := next
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24⟩ := saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have code' := setting.code .rehashNodes
  clear changes array count held
  rv_run code'
  rv_run code'
  exact handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) result.2.keeps result

/-- `_M_rehash` for the cache at `v`. The table is the first argument and the number of buckets
the second one. -/
theorem leads_rehashNodes (site : CacheRehashSite p lib H v s n cell r m) :
    Leads p lib ⟨coreRV64RehashNodesBase, r, m⟩ (Handed H ⟨coreRV64RehashNodesBase, r, m⟩
      (s.large ++ (r 2 - 4256#64, 4256) :: rehashWork v s) fun _ out =>
        Rehashed p H v s n r m out) := by
  obtain ⟨name, named⟩ := site.cache.named
  refine (rehashStart (name := name) site).bind fun t hold => ?_
  obtain ⟨at_, ⟨b, now⟩, u9⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  subst at_
  dsimp only at now u9
  have live : ∀ e ∈ s.entries, e.node ≠ 0#64 := fun e mem =>
    (now.zone site).live _ (.tail _ (List.mem_map_of_mem mem))
  have code' := now.frame.setting.code .rehashNodes
  refine Leads.bind (post := Reached (coreRV64RehashNodesBase + 128#64) fun w out =>
    ∃ es, Relinking p lib H cell v s b n name r m es [] w out) ?_ fun t hold => ?_
  · rv_run code' 128 78
    have goes := leads_relink site named now u9
    rwa [← relink_onward live] at goes
  · obtain ⟨at_, es, now⟩ := hold
    obtain ⟨_, w, out⟩ := t
    subst at_
    refine (rehashRelease site now).bind fun t hold => ?_
    obtain ⟨at_, now⟩ := hold
    obtain ⟨_, w, out⟩ := t
    subst at_
    exact rehashEnd site named now

end BtcLean.Impl.ISA.RV64.Chain
