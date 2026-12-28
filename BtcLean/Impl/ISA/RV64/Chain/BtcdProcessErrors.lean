import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Impl.ISA.RV64.Chain.ProcessParts

/-!
  # The errors of btcd's ProcessBlock for known blocks

  Checked claims:
  * `leads_processKnown`: the error for a block that the database has.
  * `leads_processWaiting`: the error for a block in the orphan pool.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {sp p : Word}
  {depth : Nat} {K : Hash256}

/-- The part of the frame that the error changes. -/
abbrev processErrorRanges (sp : Word) : List (Word × Nat) :=
  [(sp + 8#64, 48), (sp + 56#64, 2), (sp + 72#64, 16), (sp + 160#64, 40)]

/-- The results in the frame are an error and no other answer. -/
def ProcessRefused (sp : Word) (m : Memory) : Prop :=
  readLE m (sp + 57#64) 1 = 0#64 ∧ readLE m (sp + 56#64) 1 = 0#64 ∧
    readLE m (sp + 72#64) 8 = ruleErrorTable

set_option maxRecDepth 65536 in
/-- The database has the block. -/
theorem leads_processKnown (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ProcessPart.image m) (types : BtcdTypes S) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, processErrorRanges sp, 2 * G.fee, m⟩ sp depth (processErrorRanges sp)
      ((sp + 136#64, 8) :: processErrorRanges sp) [] (2 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 216)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (slot : readLE m (sp + 136#64) 8 = p) (text : Text G S p K.bytes) :
    Leads G.p G.lib ⟨0x2ee024#64, q, m⟩ (Reached G 0x2ee06e#64 sp m (processErrorRanges sp)
      (2 * G.fee) fun _ heap => ProcessRefused sp heap) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have shown := text.shown
  have input := text.own
  rw [K.2] at shown input
  delta processErrorRanges at now ⊢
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
  go_run 74
  refine now.reached (out := fun _ heap => ProcessRefused sp heap) ?_ (by go_side) (by go_side) ?_
  · region
  · refine ⟨?_, ?_, ?_⟩
    all_goals simp only [readMemory]
    all_goals rfl

set_option maxRecDepth 65536 in
/-- The orphan pool has the block. -/
theorem leads_processWaiting (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ProcessPart.image m) (types : BtcdTypes S) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, processErrorRanges sp, 2 * G.fee, m⟩ sp depth (processErrorRanges sp)
      ((sp + 136#64, 8) :: processErrorRanges sp) [] (2 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 216)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (slot : readLE m (sp + 136#64) 8 = p) (text : Text G S p K.bytes) :
    Leads G.p G.lib ⟨0x2edfb6#64, q, m⟩ (Reached G 0x2ee000#64 sp m (processErrorRanges sp)
      (2 * G.fee) fun _ heap => ProcessRefused sp heap) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have shown := text.shown
  have input := text.own
  rw [K.2] at shown input
  delta processErrorRanges at now ⊢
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
  go_run 74
  refine now.reached (out := fun _ heap => ProcessRefused sp heap) ?_ (by go_side) (by go_side) ?_
  · region
  · refine ⟨?_, ?_, ?_⟩
    all_goals simp only [readMemory]
    all_goals rfl

end BtcLean.Impl.ISA.RV64.Chain
