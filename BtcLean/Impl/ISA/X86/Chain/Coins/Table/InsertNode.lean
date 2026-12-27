import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Front

/-!
# Adding an entry to a coin cache on x86-64

`_M_insert_unique_node` of the hash table in `CCoinsViewCache`, as it is in the binary of Bitcoin
Core. The caller has made a node for an outpoint that has no entry yet.

Checked claims:

* `leads_insertNode`: the function returns the address of the node. The cache is complete and has
  the new entry. A larger array comes out of the reserve of the cache.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape Entry InsertedAs bucketWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {e : Entry} {r : Nat → Word} {m : Memory} {f : Flags}

/-- `_M_insert_unique_node` for the cache at `v` and the new entry `e`. -/
theorem leads_insertNode (site : InsertNodeSite p lib H v s e fs r m) :
    Leads p lib ⟨coreAMD64InsertNodeBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64InsertNodeBase, r, f, m, fs⟩
        (s.ranges v ++ [(r 4 - 4352#64, 4352)]) fun q out => q 0 = e.node ∧
          ∃ z c, InsertedAs (user p) H v s e (r 4) m z c out) := by
  refine (insertGrow site).bind fun t hold => ?_
  obtain ⟨at_, fsb, z, c, ready⟩ := hold
  obtain ⟨_, u, g, heap, fsb'⟩ := t
  change fsb' = fs at fsb
  subst at_ fsb'
  have linked : Leads p lib ⟨coreAMD64InsertNodeBase + 74#64, u, g, heap, fs⟩
      (Reached (coreAMD64InsertNodeBase + 108#64) fs
        (InsertTied p lib H fs v s e r m z c heap)) := by
    by_cases empty : bucketWord heap z.array (z.bucketOf e.key) = 0#64
    · exact insertEmpty site ready empty
    · exact insertUsed site ready empty
  refine linked.bind fun t hold => ?_
  obtain ⟨at_, fsb, tied⟩ := hold
  obtain ⟨_, w, g', out, fsb'⟩ := t
  change fsb' = fs at fsb
  subst at_ fsb'
  exact insertEnd site tied

end BtcLean.Impl.ISA.X86.Chain
