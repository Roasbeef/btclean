import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.ProcessParts

/-!
  # The log lines of btcd's ProcessBlock

  The function writes a line before it looks for the block, a line for an orphan and a line for a
  block that it has accepted. The arguments of a line are pointers to hashes.

  Checked claims:
  * `leads_processTrace`, `leads_processLost`, `leads_processAdded`: a line only changes a part of
    the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {sp p u t o f : Word}
  {depth : Nat} {K K' : Hash256}

set_option maxRecDepth 65536 in
/-- The line before the function looks for the block. -/
theorem leads_processTrace (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ProcessPart.image m) (logs : LogTypes S)
    (logger : LogMethod G S 0xa87720#64 112#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, [(sp + 8#64, 48)], 2 * G.fee, m⟩ sp depth [(sp + 8#64, 48)]
      [(sp + 8#64, 48), (sp + 136#64, 8)] [] (2 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 216)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (slot : readLE m (sp + 136#64) 8 = p) (text : Text G S p K.bytes) :
    Leads G.p G.lib ⟨0x2edb2c#64, q, m⟩
      (Reached G 0x2edb8e#64 sp m [(sp + 8#64, 48)] (2 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb340#64, 48) := logs.one.own
  have size : readLE S.start 0x4bb340#64 8 = 16#64 := logs.one.read 0 8 16 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa87720#64 8 = t := logger.table
  have object : readLE S.start 0xa87728#64 8 = o := logger.object
  have method := logger.method
  have shown := text.shown
  have input := text.own
  rw [K.2] at shown input
  replace now := now.input input
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 16 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_meet 0x2edb60 [5 ↦ p, 10] with q₃ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(p, 32)] 1 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.hashPointer (by region) (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line for a block that the function has accepted. -/
theorem leads_processAdded (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ProcessPart.image m) (logs : LogTypes S)
    (logger : LogMethod G S 0xa87720#64 48#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, [(sp + 8#64, 48)], 2 * G.fee, m⟩ sp depth [(sp + 8#64, 48)]
      [(sp + 8#64, 48), (sp + 136#64, 8)] [] (2 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 216)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (slot : readLE m (sp + 136#64) 8 = p) (text : Text G S p K.bytes) :
    Leads G.p G.lib ⟨0x2edd82#64, q, m⟩
      (Reached G 0x2edde4#64 sp m [(sp + 8#64, 48)] (2 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb340#64, 48) := logs.one.own
  have size : readLE S.start 0x4bb340#64 8 = 16#64 := logs.one.read 0 8 16 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa87720#64 8 = t := logger.table
  have object : readLE S.start 0xa87728#64 8 = o := logger.object
  have method := logger.method
  have shown := text.shown
  have input := text.own
  rw [K.2] at shown input
  replace now := now.input input
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 16 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_meet 0x2eddb6 [5 ↦ p, 10] with q₃ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(p, 32)] 1 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.hashPointer (by region) (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line for an orphan. It also has the hash of the parent. -/
theorem leads_processLost (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ProcessPart.image m) (logs : LogTypes S)
    (logger : LogMethod G S 0xa87720#64 80#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, [(sp + 8#64, 48)], 2 * G.fee, m⟩ sp depth [(sp + 8#64, 48)]
      [(sp + 8#64, 48), (sp + 136#64, 8), (sp + 112#64, 8)] [] (2 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 216)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (slot : readLE m (sp + 136#64) 8 = p) (text : Text G S p K.bytes)
    (slot' : readLE m (sp + 112#64) 8 = u) (text' : Text G S u K'.bytes) :
    Leads G.p G.lib ⟨0x2ede78#64, q, m⟩
      (Reached G 0x2edeec#64 sp m [(sp + 8#64, 48)] (2 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb400#64, 48) := logs.two.own
  have size : readLE S.start 0x4bb400#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa87720#64 8 = t := logger.table
  have object : readLE S.start 0xa87728#64 8 = o := logger.object
  have method := logger.method
  have shown := text.shown
  have input := text.own
  rw [K.2] at shown input
  have shown' := text'.shown
  have input' := text'.own
  rw [K'.2] at shown' input'
  replace now := (now.input input).input input'
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_meet 0x2edeb4 [5 ↦ 0x531280#64, 6 ↦ p, 7 ↦ u, 10] with q₃ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(p, 32), (u, 32)] 2 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    all_goals exact .inl (.hashPointer (by region) (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

end BtcLean.Impl.ISA.RV64.Chain
