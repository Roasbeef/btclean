import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.ConnectParts
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.LogTypes

/-!
  # The log lines of btcd's connectBestChain

  The function writes a log line about a block on a side chain. The arguments of the
  line are copies of hashes and of a height.

  Checked claims:
  * `leads_connectFork`, `leads_connectSide`: a line about a side chain only changes a
    part of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {sp a c t o f : Word}
  {x y : BlockHeader} {l l' : List BlockHeader} {depth : Nat}

/-- The part of the frame that a log line about a side chain changes. -/
abbrev sideRanges (sp : Word) : List (Word × Nat) := [(sp + 8#64, 48), (sp + 264#64, 8)]

set_option maxRecDepth 65536 in
/-- The line for a block that starts a side chain. It has the hash and the height
of the last common block. -/
theorem leads_connectFork (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ConnectPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, sideRanges sp, 5 * G.fee, m⟩ sp depth (sideRanges sp)
      ((sp, 288) :: (sp + 296#64, 24) :: sideRanges sp) [] (5 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (sp + 296#64, 24)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l)) (chain' : ChainAt G S c (y :: l'))
    (node : readLE m (sp + 304#64) 8 = a) (fork : readLE m (sp + 208#64) 8 = c)
    (place : readLE m (sp + 200#64) 8 = c + 16#64) :
    Leads G.p G.lib ⟨0x2e13e8#64, q, m⟩
      (Reached G 0x2e15bc#64 sp m (sideRanges sp) (5 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb520#64, 48) := logs.three.own
  have size : readLE S.start 0x4bb520#64 8 = 48#64 := logs.three.read 0 8 48 (by decide)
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
  delta sideRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 48 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2e1432 [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e146a [6, 10] with q₅ heap
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  go_run
  go_meet 0x2ee537 [13, 10] with q₇ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4), (q₆ 10, 32)] 3 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 48)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
  go_run 1596
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

set_option maxRecDepth 65536 in
/-- The line for a block that makes a side chain longer. -/
theorem leads_connectSide (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ConnectPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, sideRanges sp, 5 * G.fee, m⟩ sp depth (sideRanges sp)
      ((sp, 288) :: (sp + 296#64, 24) :: sideRanges sp) [] (5 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (sp + 296#64, 24)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l)) (chain' : ChainAt G S c (y :: l'))
    (node : readLE m (sp + 304#64) 8 = a) (fork : readLE m (sp + 208#64) 8 = c)
    (place : readLE m (sp + 200#64) 8 = c + 16#64) :
    Leads G.p G.lib ⟨0x2e14d4#64, q, m⟩
      (Reached G 0x2e15bc#64 sp m (sideRanges sp) (5 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb520#64, 48) := logs.three.own
  have size : readLE S.start 0x4bb520#64 8 = 48#64 := logs.three.read 0 8 48 (by decide)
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
  delta sideRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 48 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2e151e [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e1556 [6, 10] with q₅ heap
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  go_run
  go_meet 0x2e1592 [13, 10] with q₇ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32), (q₄ 10, 4), (q₆ 10, 32)] 3 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 48)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

end BtcLean.Impl.ISA.RV64.Chain
