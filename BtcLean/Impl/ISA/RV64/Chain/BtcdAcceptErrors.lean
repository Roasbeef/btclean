import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AcceptParts
import BtcLean.Impl.ISA.RV64.Chain.AcceptPhase
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The errors of maybeAcceptBlockHeader in btcd on RV64

  The function does not accept a header if its parent is unknown or invalid, or
  if the block itself is known to be invalid. It has one piece of code for each
  of these cases. The piece prints a message and returns false and a RuleError.

  Checked claims:
  * `leads_orphan`, `leads_badParent`, `leads_broken`, `leads_descends`: each
    piece returns its error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m heap : Memory}
  {cost c : Nat} {i v p : Word}

/-- The function returns false and an error with this code. -/
def Refused (G : Program) (m : Memory) (e : Option Nat) (q : Nat → Word) (heap : Memory) : Prop :=
  q 10 = 0#64 ∧ RuleVerdict G m heap (fun k => q (k + 1)) e

/-- The registers and the object that such a return needs. -/
theorem refused (no : q 10 = 0#64) (type : q 11 = ruleErrorTable)
    (fresh : Fresh G m heap [] (q 12, 24)) (own : Owned G.p.readable G.p.writable 8 (q 12, 24))
    (code : readLE heap (q 12) 8 = BitVec.ofNat 64 c) : Refused G m (some c) q heap :=
  ⟨no, .fail type fresh own code⟩

set_option maxRecDepth 65536 in
/-- The parent is unknown. -/
theorem leads_orphan (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p AcceptPart.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨u 2, acceptWrites u i v, cost, m⟩ (u 2 + 18446744073709551368#64)
      (G.deep + 808)
      [(u 2 + 18446744073709551368#64, 248)]
      [(u 2 + 18446744073709551368#64, 248), (i + 40#64, 4), (v, 4)] [] (2 * G.fee) heap)
    (site : AcceptFrame G u i v)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (back : readLE heap (u 2 + 18446744073709551368#64) 8 = u 1)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64)
    (slot : readLE heap (u 2 + 18446744073709551512#64) 8 = p)
    (shown : Shown G.p.readable 1 (p, 32)) (input : Within S.I (p, 32)) :
    Leads G.p G.lib ⟨0x2dcad2#64, q, heap⟩
      (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 40)))) := by
  obtain ⟨link, thread', frame, -, away, -, -, -⟩ := site
  have away : Away (u 2 + 18446744073709551368#64, 248) [(i + 40#64, 4), (v, 4)] :=
    fun s mem => away s (.tail _ (.tail _ mem))
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  replace now := now.input input
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.sprintf _ _ _ [(p, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The parent is invalid or comes after an invalid block. -/
theorem leads_badParent (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p AcceptPart.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨u 2, acceptWrites u i v, cost, m⟩ (u 2 + 18446744073709551368#64)
      (G.deep + 808)
      [(u 2 + 18446744073709551368#64, 248)]
      [(u 2 + 18446744073709551368#64, 248), (i + 40#64, 4), (v, 4)] [] (2 * G.fee) heap)
    (site : AcceptFrame G u i v)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (back : readLE heap (u 2 + 18446744073709551368#64) 8 = u 1)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64)
    (slot : readLE heap (u 2 + 18446744073709551512#64) 8 = p)
    (shown : Shown G.p.readable 1 (p, 32)) (input : Within S.I (p, 32)) :
    Leads G.p G.lib ⟨0x2dca80#64, q, heap⟩
      (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 41)))) := by
  obtain ⟨link, thread', frame, -, away, -, -, -⟩ := site
  have away : Away (u 2 + 18446744073709551368#64, 248) [(i + 40#64, 4), (v, 4)] :=
    fun s mem => away s (.tail _ (.tail _ mem))
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  replace now := now.input input
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.sprintf _ _ _ [(p, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The block itself is invalid. The hash is on the stack. -/
theorem leads_broken (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p AcceptPart.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨u 2, acceptWrites u i v, cost, m⟩ (u 2 + 18446744073709551368#64)
      (G.deep + 808)
      [(u 2 + 18446744073709551368#64, 248)]
      [(u 2 + 18446744073709551368#64, 248), (i + 40#64, 4), (v, 4)] [] (3 * G.fee) heap)
    (site : AcceptFrame G u i v)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (back : readLE heap (u 2 + 18446744073709551368#64) 8 = u 1)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64) :
    Leads G.p G.lib ⟨0x2dca20#64, q, heap⟩
      (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 44)))) := by
  obtain ⟨link, thread', frame, -, away, -, -, -⟩ := site
  have away : Away (u 2 + 18446744073709551368#64, 248) [(i + 40#64, 4), (v, 4)] :=
    fun s mem => away s (.tail _ (.tail _ mem))
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size' : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with v heap ⟨fresh₀, object, copy₀⟩
  go_run
  go_call rt.sprintf _ _ _ [(v 10, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hash (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The block comes after an invalid block. -/
theorem leads_descends (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p AcceptPart.image heap)
    (types : BtcdTypes S)
    (now : Now G S ⟨u 2, acceptWrites u i v, cost, m⟩ (u 2 + 18446744073709551368#64)
      (G.deep + 808)
      [(u 2 + 18446744073709551368#64, 248)]
      [(u 2 + 18446744073709551368#64, 248), (i + 40#64, 4), (v, 4)] [] (3 * G.fee) heap)
    (site : AcceptFrame G u i v)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (back : readLE heap (u 2 + 18446744073709551368#64) 8 = u 1)
    (free : readLE heap (i + 40#64) 4 = 0#64) (free' : readLE heap v 4 = 0#64) :
    Leads G.p G.lib ⟨0x2dc9be#64, q, heap⟩
      (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ (acceptWrites u i v) cost
        (Stopped S i v (Refused G m (some 41)))) := by
  obtain ⟨link, thread', frame, -, away, -, -, -⟩ := site
  have away : Away (u 2 + 18446744073709551368#64, 248) [(i + 40#64, 4), (v, 4)] :=
    fun s mem => away s (.tail _ (.tail _ mem))
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size' : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with v heap ⟨fresh₀, object, copy₀⟩
  go_run
  go_call rt.sprintf _ _ _ [(v 10, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hash (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run
  go_return
  refine ⟨still, ?_, ?_, refused rfl rfl (made _ (.head _)) error ?_⟩ <;>
    simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
