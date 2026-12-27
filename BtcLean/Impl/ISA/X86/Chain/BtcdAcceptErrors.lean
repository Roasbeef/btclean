import BtcLean.Impl.ISA.X86.Chain.AcceptPhase
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The errors of maybeAcceptBlockHeader in btcd on x86-64

  The function returns false and a RuleError if the parent is unknown, if the
  parent is invalid or if the block itself is known to be invalid.

  Checked claims:
  * `leads_orphan`, `leads_badParent`, `leads_broken` and `leads_descends`: the
    function returns the error with this code. The index stays the same.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m heap : Memory} {f g : Flags}
  {cost c : Nat} {i v p fs : Word}

/-- The function returns false and an error with this code. -/
def Refused (G : Program) (m : Memory) (e : Option Nat) (q : Nat → Word) (heap : Memory) : Prop :=
  q 0 = 0#64 ∧ RuleVerdict G m heap (fun k => if k = 0 then q 3 else q 1) e

/-- The registers and the object that such a return needs. -/
theorem refused (no : q 0 = 0#64) (type : q 3 = ruleErrorTable)
    (fresh : Fresh G.base m heap [] (q 1, 24)) (own : Owned (reads G.p) (writes G.p) 8 (q 1, 24))
    (code : readLE heap (q 1) 8 = BitVec.ofNat 64 c) : Refused G m (some c) q heap :=
  ⟨no, .fail type fresh own code⟩

set_option maxRecDepth 65536 in
/-- The parent is unknown. -/
theorem leads_orphan (rt : Runtime G) (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (mid : Midway G 248 u m q heap)
    (now : Now G.base S ⟨u 4, acceptWrites u i v, cost, m⟩ (u 4 + 18446744073709551360#64)
      (G.deep + 816) [(u 4 + 18446744073709551360#64, 256)]
      [(u 4 + 18446744073709551360#64, 256), (u 4, 8), (i + 40#64, 4), (v, 4)] [] (2 * G.fee)
      heap)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64)
    (slot : readLE heap (u 4 + 18446744073709551504#64) 8 = p)
    (shown : Shown (reads G.p) 1 (p, 32)) (input : Within S.I (p, 32)) :
    Leads G.p G.lib ⟨0x7a207f#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 40)))) := by
  have flag := rt.flag
  have own : Within S.I (0xa42ba0#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  replace now := now.input input
  xgo_resume 248
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(p, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The parent is invalid or comes after an invalid block. -/
theorem leads_badParent (rt : Runtime G) (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (mid : Midway G 248 u m q heap)
    (now : Now G.base S ⟨u 4, acceptWrites u i v, cost, m⟩ (u 4 + 18446744073709551360#64)
      (G.deep + 816) [(u 4 + 18446744073709551360#64, 256)]
      [(u 4 + 18446744073709551360#64, 256), (u 4, 8), (i + 40#64, 4), (v, 4)] [] (2 * G.fee)
      heap)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64)
    (slot : readLE heap (u 4 + 18446744073709551504#64) 8 = p)
    (shown : Shown (reads G.p) 1 (p, 32)) (input : Within S.I (p, 32)) :
    Leads G.p G.lib ⟨0x7a1ffa#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 41)))) := by
  have flag := rt.flag
  have own : Within S.I (0xa42ba0#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  replace now := now.input input
  xgo_resume 248
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(p, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The block itself is invalid. The hash is on the stack. -/
theorem leads_broken (rt : Runtime G) (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (mid : Midway G 248 u m q heap)
    (now : Now G.base S ⟨u 4, acceptWrites u i v, cost, m⟩ (u 4 + 18446744073709551360#64)
      (G.deep + 816) [(u 4 + 18446744073709551360#64, 256)]
      [(u 4 + 18446744073709551360#64, 256), (u 4, 8), (i + 40#64, 4), (v, 4)] [] (3 * G.fee)
      heap)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64) :
    Leads G.p G.lib ⟨0x7a1f62#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 44)))) := by
  have flag := rt.flag
  have own : Within S.I (0xa42ba0#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size' : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  xgo_resume 248
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with v heap ⟨fresh₀, object, copy₀⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hash (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The block comes after an invalid block. -/
theorem leads_descends (rt : Runtime G) (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (mid : Midway G 248 u m q heap)
    (now : Now G.base S ⟨u 4, acceptWrites u i v, cost, m⟩ (u 4 + 18446744073709551360#64)
      (G.deep + 816) [(u 4 + 18446744073709551360#64, 256)]
      [(u 4 + 18446744073709551360#64, 256), (u 4, 8), (i + 40#64, 4), (v, 4)] [] (3 * G.fee)
      heap)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64) :
    Leads G.p G.lib ⟨0x7a1ecb#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 41)))) := by
  have flag := rt.flag
  have own : Within S.I (0xa42ba0#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size' : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  xgo_resume 248
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with v heap ⟨fresh₀, object, copy₀⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hash (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  xgo_run
  xgo_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.X86.Chain
