import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.HoldLine
import BtcLean.Impl.ISA.X86.Chain.LogTypes
import BtcLean.Impl.ISA.X86.Chain.SwitchParts

/-!
  # The log lines of btcd's reorganizeChain on x86-64

  The function writes three lines: about the last common block, the old tip and the new
  tip. The arguments of a line are a hash and a height.

  Checked claims:
  * `leads_switchForkLog`, `leads_switchOldLog`, `leads_switchNewLog`: a line only changes
    a part of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {g : Flags}
  {sp a t o f fs : Word}
  {x : BlockHeader} {l : List BlockHeader} {depth : Nat}

/-- The part of the frame that a log line changes. -/
abbrev lineRanges (sp : Word) : List (Word × Nat) := [(sp, 56), (sp + 224#64, 8)]

set_option maxRecDepth 65536 in
/-- The line about the last common block. -/
theorem leads_switchForkLog (rt : Runtime G) (parts : Linked G.p SwitchPart.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (logger : InfoLogger G S 0xfb1620#64 t o f)
    (deep : G.deep + 512 ≤ depth)
    (now : Now G.base S ⟨sp, lineRanges sp, 4 * G.fee, m⟩ sp depth (lineRanges sp)
      ((sp, 256) :: lineRanges sp) [] (4 * G.fee) m)
    (high : sp.toNat + 8 ≤ G.top) (frame : Owned (reads G.p) (writes G.p) 8 (sp, 256))
    (regs : HoldRegs G (sp + 8#64) q)
    (chain : ChainAt G.base S a (x :: l)) (slot : readLE m (sp + 160#64) 8 = a) :
    Leads G.p G.lib ⟨0x7a611d#64, q, g, m, fs⟩
      (LineDone G 0x7a61e2#64 fs sp m (lineRanges sp) (4 * G.fee)) := by
  obtain ⟨top, thread, low_zero, high_zero, forward⟩ := regs
  have flag := rt.flag
  have own : Within S.I (0x9d1f20#64, 48) := logs.two.own
  have size : readLE S.start 0x9d1f20#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have own' : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size' : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  delta lineRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  xgo_run
  xgo_meet 0x7a6174 [0, 2] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7a61b4 [0, 7] with q₅ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 32), (q₄ 0, 4)] 2 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
  exact line_done now (by hold_regs)

set_option maxRecDepth 65536 in
/-- The line about the old tip. It passes a pointer to the hash. -/
theorem leads_switchOldLog (rt : Runtime G) (parts : Linked G.p SwitchPart.image m)
    (logs : LogTypes S) (logger : InfoLogger G S 0xfb1620#64 t o f)
    (deep : G.deep + 512 ≤ depth)
    (now : Now G.base S ⟨sp, lineRanges sp, 3 * G.fee, m⟩ sp depth (lineRanges sp)
      ((sp, 256) :: lineRanges sp) [] (3 * G.fee) m)
    (high : sp.toNat + 8 ≤ G.top) (frame : Owned (reads G.p) (writes G.p) 8 (sp, 256))
    (regs : HoldRegs G (sp + 8#64) q)
    (chain : ChainAt G.base S a (x :: l)) (slot : readLE m (sp + 120#64) 8 = a) :
    Leads G.p G.lib ⟨0x7a61e2#64, q, g, m, fs⟩
      (LineDone G 0x7a6285#64 fs sp m (lineRanges sp) (3 * G.fee)) := by
  obtain ⟨top, thread, low_zero, high_zero, forward⟩ := regs
  have flag := rt.flag
  have own : Within S.I (0x9d1f20#64, 48) := logs.two.own
  have size : readLE S.start 0x9d1f20#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  delta lineRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  xgo_run
  xgo_meet 0x7a6219 [0, 1, 2] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7a6259 [0, 7] with q₅ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(a + 16#64, 32), (q₄ 0, 4)] 2 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hashPointer (by region) (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
  exact line_done now (by hold_regs)

set_option maxRecDepth 65536 in
/-- The line about the new tip. -/
theorem leads_switchNewLog (rt : Runtime G) (parts : Linked G.p SwitchPart.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (logger : InfoLogger G S 0xfb1620#64 t o f)
    (deep : G.deep + 512 ≤ depth)
    (now : Now G.base S ⟨sp, lineRanges sp, 4 * G.fee, m⟩ sp depth (lineRanges sp)
      ((sp, 256) :: lineRanges sp) [] (4 * G.fee) m)
    (high : sp.toNat + 8 ≤ G.top) (frame : Owned (reads G.p) (writes G.p) 8 (sp, 256))
    (regs : HoldRegs G (sp + 8#64) q)
    (chain : ChainAt G.base S a (x :: l)) (slot : readLE m (sp + 152#64) 8 = a) :
    Leads G.p G.lib ⟨0x7a6285#64, q, g, m, fs⟩
      (LineDone G 0x7a634a#64 fs sp m (lineRanges sp) (4 * G.fee)) := by
  obtain ⟨top, thread, low_zero, high_zero, forward⟩ := regs
  have flag := rt.flag
  have own : Within S.I (0x9d1f20#64, 48) := logs.two.own
  have size : readLE S.start 0x9d1f20#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have own' : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size' : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  delta lineRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  xgo_run
  xgo_meet 0x7a62de [0, 9] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7a631e [0, 7] with q₅ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 32), (q₄ 0, 4)] 2 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
  exact line_done now (by hold_regs)

end BtcLean.Impl.ISA.X86.Chain
