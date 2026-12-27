import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Front

/-!
# Adding an entry to a coin cache on RV64

`_M_insert_unique_node` of the hash table in `CCoinsViewCache`, as it is in the binary of Bitcoin
Core. The caller has made a node for an outpoint that has no entry yet.

Checked claims:

* `leads_insertNode`: the function returns the address of the node. The cache is complete and has
  the new entry. A larger array comes out of the reserve of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {e : Entry} {r : Nat → Word} {m : Memory}

/-- `_M_insert_unique_node` for the cache at `v` and the new entry `e`. -/
theorem leads_insertNode (site : InsertNodeSite p lib H v s e cell r m) :
    Leads p lib ⟨coreRV64InsertNodeBase, r, m⟩ (Handed H ⟨coreRV64InsertNodeBase, r, m⟩
      (s.ranges v ++ [(r 2 - 4352#64, 4352)]) fun q out => q 10 = e.node ∧
        ∃ z c, InsertedAs p H v s e (r 2) m z c out) := by
  refine (insertGrow site).bind fun t hold => ?_
  obtain ⟨z, c, ready, word, at_⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  dsimp only at ready word at_
  rw [at_]
  have linked : Leads p lib ⟨if u 14 = 0#64 then coreRV64InsertNodeBase + 164#64
      else coreRV64InsertNodeBase + 86#64, u, heap⟩ (Reached (coreRV64InsertNodeBase + 98#64)
        (InsertTied p lib H cell v s e r m z c heap)) := by
    split
    · exact insertEmpty site ready (word.symm.trans ‹_›)
    · exact insertUsed site ready word ‹_›
  refine linked.bind fun t hold => ?_
  obtain ⟨at_, tied⟩ := hold
  obtain ⟨_, w, out⟩ := t
  subst at_
  exact insertEnd site tied

end BtcLean.Impl.ISA.RV64.Chain
