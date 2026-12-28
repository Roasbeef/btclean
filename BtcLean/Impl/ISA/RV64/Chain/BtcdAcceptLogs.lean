import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AcceptParts
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.LogTypes

/-!
  # The log lines of btcd's maybeAcceptBlockHeader

  The function writes a log line about the new block. The arguments of the line
  are copies of the hash and of the height of some nodes.

  Checked claims:
  * `leads_logDirect`, `leads_logSwitch`, `leads_logFork`, `leads_logExtend`: each
    line only changes a part of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {sp a c t o f : Word}
  {x y : BlockHeader} {l l' : List BlockHeader}

/-- The part of the frame that a log line changes. -/
abbrev logRanges (sp : Word) : List (Word × Nat) := [(sp + 8#64, 48), (sp + 232#64, 16)]

set_option maxRecDepth 65536 in
/-- The line with the hash of a block on top of the header chain. -/
theorem leads_logDirect (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : Logger G S 0xa87720#64 t o f)
    (now : Now G S ⟨sp, logRanges sp, 3 * G.fee, m⟩ sp (G.deep + 808) (logRanges sp)
      ((sp, 248) :: logRanges sp) [] (3 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l))
    (node : readLE m (sp + 152#64) 8 = a) :
    Leads G.p G.lib ⟨0x2dc502#64, q, m⟩
      (Reached G 0x2dc57a#64 sp m (logRanges sp) (3 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb340#64, 48) := logs.one.own
  have size : readLE S.start 0x4bb340#64 8 = 16#64 := logs.one.read 0 8 16 (by decide)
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
  delta logRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 16 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2dc550 [13, 10] with q₃ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32)] 1 with q₄ heap ⟨⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    interval_cases i
    simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.hash obj₂.toShown (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line with the hashes and the heights of the new tip and of the old one. -/
theorem leads_logSwitch (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (logger : InfoLogger G S 0xa87720#64 t o f)
    (now : Now G S ⟨sp, logRanges sp, 6 * G.fee, m⟩ sp (G.deep + 808) (logRanges sp)
      ((sp, 248) :: logRanges sp) [] (6 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l)) (chain' : ChainAt G S c (y :: l'))
    (node : readLE m (sp + 152#64) 8 = a) (tip : readLE m (sp + 128#64) 8 = c) :
    Leads G.p G.lib ⟨0x2dc83a#64, q, m⟩
      (Reached G 0x2dc962#64 sp m (logRanges sp) (6 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb5e0#64, 48) := four.own
  have size : readLE S.start 0x4bb5e0#64 8 = 64#64 := four.read 0 8 64 (by decide)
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
  have shown₂ := chain'.1.shown
  have own₂ := chain'.1.own
  delta logRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 64 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2dc884 [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2dc8bc [6, 10] with q₅ heap
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  go_run
  go_meet 0x2dc900 [6, 10] with q₇ heap
  go_run
  go_call rt.convT32 _ _ _ with q₈ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_meet 0x2dc938 [13, 10] with q₉ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4), (q₆ 10, 32), (q₈ 10, 4)] 4 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 64)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line for a block that starts a side chain. It has the hash and the height
of the last common block. -/
theorem leads_logFork (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (logger : InfoLogger G S 0xa87720#64 t o f)
    (now : Now G S ⟨sp, logRanges sp, 6 * G.fee, m⟩ sp (G.deep + 808) (logRanges sp)
      ((sp, 248) :: logRanges sp) [] (6 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l)) (chain' : ChainAt G S c (y :: l'))
    (node : readLE m (sp + 152#64) 8 = a) (fork : readLE m (sp + 168#64) 8 = c)
    (place : readLE m (sp + 160#64) 8 = c + 16#64) :
    Leads G.p G.lib ⟨0x2dc5da#64, q, m⟩
      (Reached G 0x2dc81e#64 sp m (logRanges sp) (6 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb5e0#64, 48) := four.own
  have size : readLE S.start 0x4bb5e0#64 8 = 64#64 := four.read 0 8 64 (by decide)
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
  have shown₂ := chain'.1.shown
  have own₂ := chain'.1.own
  delta logRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 64 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2dc624 [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2dc65c [6, 10] with q₅ heap
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  go_run
  go_meet 0x2dc698 [6, 10] with q₇ heap
  go_run
  go_call rt.convT32 _ _ _ with q₈ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_meet 0x2dc6d0 [13, 10] with q₉ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4), (q₆ 10, 32), (q₈ 10, 4)] 4 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 64)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
  go_run 580
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line for a block that makes a side chain longer. -/
theorem leads_logExtend (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (logger : InfoLogger G S 0xa87720#64 t o f)
    (now : Now G S ⟨sp, logRanges sp, 6 * G.fee, m⟩ sp (G.deep + 808) (logRanges sp)
      ((sp, 248) :: logRanges sp) [] (6 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 248)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l)) (chain' : ChainAt G S c (y :: l'))
    (node : readLE m (sp + 152#64) 8 = a) (fork : readLE m (sp + 168#64) 8 = c)
    (place : readLE m (sp + 160#64) 8 = c + 16#64) :
    Leads G.p G.lib ⟨0x2dc6fe#64, q, m⟩
      (Reached G 0x2dc81e#64 sp m (logRanges sp) (6 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb5e0#64, 48) := four.own
  have size : readLE S.start 0x4bb5e0#64 8 = 64#64 := four.read 0 8 64 (by decide)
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
  have shown₂ := chain'.1.shown
  have own₂ := chain'.1.own
  delta logRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 64 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2dc748 [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2dc780 [6, 10] with q₅ heap
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  go_run
  go_meet 0x2dc7bc [6, 10] with q₇ heap
  go_run
  go_call rt.convT32 _ _ _ with q₈ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_meet 0x2dc7f4 [13, 10] with q₉ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4), (q₆ 10, 32), (q₈ 10, 4)] 4 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 64)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

end BtcLean.Impl.ISA.RV64.Chain
