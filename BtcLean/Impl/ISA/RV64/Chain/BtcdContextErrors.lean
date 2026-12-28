import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.ContextParts
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The errors of CheckBlockHeaderContext in btcd on RV64

  The function has one piece of code for each error. It prints a message and
  returns a RuleError with the code of the broken rule.

  Checked claims:
  * `leads_wrongBits`, `leads_oldTime`, `leads_oldVersion`,
    `leads_badCheckpoint`, `leads_oldFork`: each piece returns its error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {cost n : Nat} {o : Word}

set_option maxRecDepth 65536 in
/-- The error for a block that has the wrong target. -/
theorem leads_wrongBits (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p ContextPart.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56), (r 15 + 240#64, 16)], cost, m⟩
      (r 2 + 18446744073709551304#64) (G.deep + 496) [(r 2 + 18446744073709551304#64, 312)]
      [(r 2 + 18446744073709551304#64, 312)] [] (4 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551304#64, 312))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551304#64) (thread : q 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551304#64) 8 = r 1) :
    Leads G.p G.lib ⟨0x2fb1f0#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 8)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.convT32 _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_call rt.convT32 _ _ _ with v heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 4), (v 10, 4)] 2 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .number _ 4 (by decide) (by region) (by region)
    · exact .number _ 4 (by decide) (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a time that is not after the median. -/
theorem leads_oldTime (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p ContextPart.image heap)
    (types : BtcdTypes S) (head : HeaderAt G S (r 10) h)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56), (r 15 + 240#64, 16)], cost, m⟩
      (r 2 + 18446744073709551304#64) (G.deep + 496) [(r 2 + 18446744073709551304#64, 312)]
      [(r 10, 104), (r 2 + 18446744073709551304#64, 312), (r 2 + 8#64, 56)] [] (4 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551304#64, 312))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551304#64) (thread : q 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551304#64) 8 = r 1)
    (at_ : readLE heap (r 2 + 8#64) 8 = r 10)
    (zone' : readLE heap (r 2 + 18446744073709551600#64) 8 = localZone) :
    Leads G.p G.lib ⟨0x2fb15e#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 5)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have own' : Within S.I (0x58c840#64, 48) := types.time.own
  have size' : readLE S.start 0x58c840#64 8 = 24#64 := types.time.read 0 8 24 (by decide)
  have shown := head.shown
  have mine := head.own
  have zone := head.zone
  have zone₁ : readLE heap (r 10 + 88#64) 8 = 0#64 ∨ readLE heap (r 10 + 88#64) 8 = localZone := by
    simpa only [readMemory] using zone
  go_run
  go_call rt.convT _ _ _ 24 8 with u heap ⟨fresh, object, copy⟩
  replace zone₁ : readLE heap (u 10 + 16#64) 8 = 0#64 ∨
      readLE heap (u 10 + 16#64) 8 = localZone := by
    simpa only [readMemory, BitVec.add_assoc, addLiterals] using zone₁
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨fresh₂, object₂, copy₂⟩
  have zone₂ : readLE heap (v 10 + 16#64) 8 = localZone := by
    simp only [readMemory]
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 24), (v 10, 24)] 2 with q heap ⟨text, fresh', string⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · refine .time (by region) ?_ (by region)
      simpa only [readMemory] using zone₁
    · refine .time (by region) (.inr ?_) (by region)
      simp only [readMemory]
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh₃, error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a version that is too old. -/
theorem leads_oldVersion (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p ContextPart.image heap)
    (types : BtcdTypes S) (head : HeaderAt G S (r 10) h)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56), (r 15 + 240#64, 16)], cost, m⟩
      (r 2 + 18446744073709551304#64) (G.deep + 496) [(r 2 + 18446744073709551304#64, 312)]
      [(r 2 + 18446744073709551304#64, 312)] [] (3 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551304#64, 312))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551304#64) (thread : q 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551304#64) 8 = r 1)
    (at_ : q 6 = r 10) :
    Leads G.p G.lib ⟨0x2fae90#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 3)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have own' := head.own
  have shown' := head.shown
  go_run
  go_call rt.convT32 _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 4)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .number _ 4 (by decide) (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a block without the hash of the checkpoint. -/
theorem leads_badCheckpoint (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p ContextPart.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56), (r 15 + 240#64, 16)], cost, m⟩
      (r 2 + 18446744073709551304#64) (G.deep + 496) [(r 2 + 18446744073709551304#64, 312)]
      [(r 2 + 18446744073709551304#64, 312)] [] (3 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551304#64, 312))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551304#64) (thread : q 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551304#64) 8 = r 1) :
    Leads G.p G.lib ⟨0x304c18#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 11)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.convT32 _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 4)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .number _ 4 (by decide) (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a block before the latest checkpoint. -/
theorem leads_oldFork (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (parts : Linked G.p ContextPart.image heap)
    (types : BtcdTypes S) (tables : BtcdTables G S) (node : NodeAt G S o h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56), (r 15 + 240#64, 16)], cost, m⟩
      (r 2 + 18446744073709551304#64) (G.deep + 496) [(r 2 + 18446744073709551304#64, 312)]
      [(r 2 + 18446744073709551304#64, 312)] [] (4 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551304#64, 312))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551304#64) (thread : q 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551304#64) 8 = r 1)
    (slot : readLE heap (r 2 + 18446744073709551448#64) 8 = nodeTable)
    (slot' : readLE heap (r 2 + 18446744073709551480#64) 8 = o) :
    Leads G.p G.lib ⟨0x2fb05c#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 12)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have shown₁ : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own₁ : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0x5edb48#64 8 = 0x2dd1f8#64 :=
    tables.blockNode.constant.read 32 8 0x2dd1f8 (by decide)
  have shown₂ := node.shown
  have own₂ := node.own
  have height := node.height
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_run
  go_call rt.convT32 _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_call rt.convT32 _ _ _ with v heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 4), (v 10, 4)] 2 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .number _ 4 (by decide) (by region) (by region)
    · exact .number _ 4 (by decide) (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
