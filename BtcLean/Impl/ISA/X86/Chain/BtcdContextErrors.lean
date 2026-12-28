import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The errors of CheckBlockHeaderContext in btcd on x86-64

  The function has one piece of code for each error. It prints a message and
  returns a RuleError with the code of the broken rule.

  Checked claims:
  * `leads_wrongBits`, `leads_oldTime`, `leads_oldVersion`,
    `leads_badCheckpoint`, `leads_oldFork`: each piece returns its error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given NodeAt Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {f g : Flags} {fs : Word}
  {cost n : Nat} {o : Word}

set_option maxRecDepth 65536 in
/-- The error for a block that has the wrong target. -/
theorem leads_wrongBits (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320) cost)
    (mid : Midway G 312 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56), (r 8 + 240#64, 16)], cost, m⟩
      (r 4 + 18446744073709551296#64) (G.deep + 496) [(r 4 + 18446744073709551296#64, 320)]
      [(r 4 + 18446744073709551296#64, 320), (r 4, 8)] [] (4 * G.fee) heap) :
    Leads G.p G.lib ⟨0x7cb361#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 8)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  xgo_resume 312
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with v heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 4), (v 0, 4)] 2 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .number _ 4 (by decide) (by region) (by region)
    · exact .number _ 4 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a time that is not after the median. -/
theorem leads_oldTime (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S) (head : HeaderAt G S (r 0) h)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320) cost)
    (mid : Midway G 312 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56), (r 8 + 240#64, 16)], cost, m⟩
      (r 4 + 18446744073709551296#64) (G.deep + 496) [(r 4 + 18446744073709551296#64, 320)]
      [(r 0, 104), (r 4 + 18446744073709551296#64, 320), (r 4 + 8#64, 56), (r 4, 8)] []
        (4 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (at_ : readLE heap (r 4 + 8#64) 8 = r 0)
    (zone' : readLE heap (r 4 + 18446744073709551592#64) 8 = localZone) :
    Leads G.p G.lib ⟨0x7cb263#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 5)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  xgo_resume 312
  have own' : Within S.I (0xaaff40#64, 48) := types.time.own
  have size' : readLE S.start 0xaaff40#64 8 = 24#64 := types.time.read 0 8 24 (by decide)
  have shown : Shown (reads G.p) _ _ := head.shown
  have mine := head.own
  have zone := head.zone
  have zone₁ : readLE heap (r 0 + 88#64) 8 = 0#64 ∨ readLE heap (r 0 + 88#64) 8 = localZone := by
    simpa only [readMemory] using zone
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with u heap ⟨fresh, object, copy⟩
  replace zone₁ : readLE heap (u 0 + 16#64) 8 = 0#64 ∨
      readLE heap (u 0 + 16#64) 8 = localZone := by
    simpa only [readMemory, BitVec.add_assoc, addLiterals] using zone₁
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh₂, object₂, copy₂⟩
  have zone₂ : readLE heap (v 0 + 16#64) 8 = localZone := by
    simp only [readMemory]
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 24), (v 0, 24)] 2 with q heap ⟨text, fresh', string⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · refine .time (by region) ?_ (by region)
      simpa only [readMemory] using zone₁
    · refine .time (by region) (.inr ?_) (by region)
      simp only [readMemory]
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh₃, error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a version that is too old. -/
theorem leads_oldVersion (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S) (head : HeaderAt G S (r 0) h)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320) cost)
    (mid : Midway G 312 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56), (r 8 + 240#64, 16)], cost, m⟩
      (r 4 + 18446744073709551296#64) (G.deep + 496) [(r 4 + 18446744073709551296#64, 320)]
      [(r 4 + 18446744073709551296#64, 320), (r 4, 8)] [] (3 * G.fee) heap)
    (at_ : q 2 = r 0) :
    Leads G.p G.lib ⟨0x7caf2c#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 3)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  xgo_resume 312
  have own' := head.own
  have shown' : Shown (reads G.p) _ _ := head.shown
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 4)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .number _ 4 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a block without the hash of the checkpoint. -/
theorem leads_badCheckpoint (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320) cost)
    (mid : Midway G 312 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56), (r 8 + 240#64, 16)], cost, m⟩
      (r 4 + 18446744073709551296#64) (G.deep + 496) [(r 4 + 18446744073709551296#64, 320)]
      [(r 4 + 18446744073709551296#64, 320), (r 4, 8)] [] (3 * G.fee) heap) :
    Leads G.p G.lib ⟨0x7cb1bd#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 11)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  xgo_resume 312
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 4)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .number _ 4 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The error for a block before the latest checkpoint. -/
theorem leads_oldFork (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S) (tables : BtcdTables G S) (node : NodeAt G.base S o h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320) cost)
    (mid : Midway G 312 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56), (r 8 + 240#64, 16)], cost, m⟩
      (r 4 + 18446744073709551296#64) (G.deep + 496) [(r 4 + 18446744073709551296#64, 320)]
      [(r 4 + 18446744073709551296#64, 320), (r 4, 8)] [] (4 * G.fee) heap)
    (slot : readLE heap (r 4 + 18446744073709551440#64) 8 = nodeTable)
    (slot' : readLE heap (r 4 + 18446744073709551472#64) 8 = o) :
    Leads G.p G.lib ⟨0x7cb0d6#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => RuleVerdict G m heap q (some 12)) := by
  have flag := rt.flag
  have own : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have shown₁ : Shown (reads G.p) 8 (0xb13200#64, 64) := tables.blockNode.shown
  have own₁ : Within S.I (0xb13200#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0xb13220#64 8 = 0x7a5720#64 :=
    tables.blockNode.constant.read 32 8 0x7a5720 (by decide)
  have shown₂ : Shown (reads G.p) _ _ := node.shown
  have own₂ := node.own
  have height := node.height
  xgo_resume 312
  xgo_run
  xgo_run
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with v heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 4), (v 0, 4)] 2 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .number _ 4 (by decide) (by region) (by region)
    · exact .number _ 4 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine .fail rfl (made _ (.head _)) error ?_
  simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.X86.Chain
