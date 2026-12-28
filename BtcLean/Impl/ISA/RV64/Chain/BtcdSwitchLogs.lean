import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts

/-!
  # The log lines of btcd's reorganizeChain

  The function writes three lines: about the last common block, the old tip and the new
  tip. The arguments of a line are a hash and a height.

  Checked claims:
  * `leads_switchForkLog`, `leads_switchOldLog`, `leads_switchNewLog`: a line only changes
    a part of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {sp a t o f : Word}
  {x : BlockHeader} {l : List BlockHeader} {depth : Nat}

/-- The part of the frame that a log line changes. -/
abbrev lineRanges (sp : Word) : List (Word × Nat) := [(sp + 8#64, 48), (sp + 224#64, 8)]

set_option maxRecDepth 65536 in
/-- The line about the last common block. -/
theorem leads_switchForkLog (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p SwitchPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, lineRanges sp, 4 * G.fee, m⟩ sp depth (lineRanges sp)
      ((sp, 248) :: lineRanges sp) [] (4 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l))
    (slot : readLE m (sp + 160#64) 8 = a) :
    Leads G.p G.lib ⟨0x2dff52#64, q, m⟩
      (Reached G 0x2dfffe#64 sp m (lineRanges sp) (4 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb400#64, 48) := logs.two.own
  have size : readLE S.start 0x4bb400#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have own' : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size' : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa87720#64 8 = t := logger.table
  have object : readLE S.start 0xa87728#64 8 = o := logger.object
  have method := logger.method
  have shown₁ := chain.1.shown
  have own₁ := chain.1.own
  delta lineRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2dff9c [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2dffd4 [13, 10] with q₅ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4)] 2 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line about the old tip. It passes a pointer to the hash. -/
theorem leads_switchOldLog (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p SwitchPart.image m) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, lineRanges sp, 3 * G.fee, m⟩ sp depth (lineRanges sp)
      ((sp, 248) :: lineRanges sp) [] (3 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l))
    (slot : readLE m (sp + 120#64) 8 = a) :
    Leads G.p G.lib ⟨0x2dfffe#64, q, m⟩
      (Reached G 0x2ea610#64 sp m (lineRanges sp) (3 * G.fee) fun _ _ => True) := by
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
  have shown₁ := chain.1.shown
  have own₁ := chain.1.own
  delta lineRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  go_run
  go_meet 0x2e0036 [6, 7, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e006e [13, 10] with q₅ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(a + 16#64, 32), (q₄ 10, 4)] 2 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hashPointer (by region) (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line about the new tip. -/
theorem leads_switchNewLog (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p SwitchPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, lineRanges sp, 4 * G.fee, m⟩ sp depth (lineRanges sp)
      ((sp, 248) :: lineRanges sp) [] (4 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l))
    (slot : readLE m (sp + 152#64) 8 = a) :
    Leads G.p G.lib ⟨0x2ea610#64, q, m⟩
      (Reached G 0x2eae38#64 sp m (lineRanges sp) (4 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb400#64, 48) := logs.two.own
  have size : readLE S.start 0x4bb400#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have own' : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size' : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa87720#64 8 = t := logger.table
  have object : readLE S.start 0xa87728#64 8 = o := logger.object
  have method := logger.method
  have shown₁ := chain.1.shown
  have own₁ := chain.1.own
  delta lineRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2e00e6 [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e011e [13, 10] with q₅ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4)] 2 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

end BtcLean.Impl.ISA.RV64.Chain
