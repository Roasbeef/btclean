import BtcLean.Impl.ISA.BlockImages.BtcdAcceptAMD64
import BtcLean.Impl.ISA.X86.Chain.AcceptRun
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.LogTypes

/-!
  # The log lines of btcd's maybeAcceptBlockHeader on x86-64

  The function writes a log line about the new block. The arguments of the line
  are copies of the hash and of the height of some nodes.

  Checked claims:
  * `leads_logDirect`, `leads_logSwitch`, `leads_logFork`, `leads_logExtend`: each
    line only changes a part of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Constant Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m m₀ : Memory} {a c t o j fs : Word}
  {g : Flags} {x y : BlockHeader} {l l' : List BlockHeader} {rs : List (Word × Nat)} {cost : Nat}

set_option maxRecDepth 65536 in
/-- The line with the hash of a block on top of the header chain. -/
theorem leads_logDirect (rt : Runtime G)
    (parts : Linked G.p BtcdAcceptAMD64.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j)
    (ready : Ready G S u m₀ rs [] (G.deep + 816 + 256) cost) (mid : Midway G 248 u m₀ q m)
    (now : Now G.base S ⟨u 4 + 18446744073709551360#64, logRanges u, 3 * G.fee, m⟩
      (u 4 + 18446744073709551360#64) (G.deep + 816) (logRanges u)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: logRanges u) [] (3 * G.fee) m)
    (chain : ChainAt G.base S a (x :: l))
    (node : readLE m (u 4 + 18446744073709551512#64) 8 = a) :
    Leads G.p G.lib ⟨0x7a492d#64, q, g, m, fs⟩ (Arrived G 0x7a49b2#64 fs
      (u 4 + 18446744073709551360#64) 248 u m₀ m (logRanges u) (3 * G.fee)) := by
  have flag := rt.flag
  have own : Within S.I (0x9de660#64, 48) := logs.one.own
  have size : readLE S.start 0x9de660#64 8 = 16#64 := logs.one.read 0 8 16 (by decide)
  have own' : Within S.I (0xa17480#64, 48) := types.hash.own
  have size' : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfc67d0#64 8 = t := logger.table
  have object : readLE S.start 0xfc67d8#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  replace ready := ready.bare
  delta logRanges at now ⊢
  xgo_resume 248
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 16 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  xgo_run
  xgo_meet 0x7a4986 [0, 7] with q₃ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 32)] 1 with q₄ heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    interval_cases i
    simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.hash obj₂.toShown (by region))
  exact arrived now (by xgo_midway)

set_option maxRecDepth 65536 in
/-- The line with the hashes and the heights of the new tip and of the old one. -/
theorem leads_logSwitch (rt : Runtime G)
    (parts : Linked G.p BtcdAcceptAMD64.image m) (types : BtcdTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (logger : InfoLogger G S 0xfc67d0#64 t o j)
    (ready : Ready G S u m₀ rs [] (G.deep + 816 + 256) cost) (mid : Midway G 248 u m₀ q m)
    (now : Now G.base S ⟨u 4 + 18446744073709551360#64, logRanges u, 6 * G.fee, m⟩
      (u 4 + 18446744073709551360#64) (G.deep + 816) (logRanges u)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: logRanges u) [] (6 * G.fee) m)
    (chain : ChainAt G.base S a (x :: l)) (chain' : ChainAt G.base S c (y :: l'))
    (node : readLE m (u 4 + 18446744073709551512#64) 8 = a)
    (tip : readLE m (u 4 + 18446744073709551488#64) 8 = c) :
    Leads G.p G.lib ⟨0x7a4d2a#64, q, g, m, fs⟩ (Arrived G 0x7a4e78#64 fs
      (u 4 + 18446744073709551360#64) 248 u m₀ m (logRanges u) (6 * G.fee)) := by
  have flag := rt.flag
  have own : Within S.I (0x9de900#64, 48) := four.own
  have size : readLE S.start 0x9de900#64 8 = 64#64 := four.read 0 8 64 (by decide)
  have own' : Within S.I (0xa17480#64, 48) := types.hash.own
  have size' : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfc67d0#64 8 = t := logger.table
  have object : readLE S.start 0xfc67d8#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  have shown₂ : Shown (reads G.p) _ _ := chain'.1.shown
  have own₂ := chain'.1.own
  replace ready := ready.bare
  delta logRanges at now ⊢
  xgo_resume 248
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 64 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  xgo_run
  xgo_meet 0x7a4d81 [0, 2] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7a4dc1 [0, 2] with q₅ heap
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  xgo_run
  xgo_meet 0x7a4e0c [0, 2] with q₇ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₈ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_meet 0x7a4e4c [0, 7] with q₉ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 32), (q₄ 0, 4), (q₆ 0, 32), (q₈ 0, 4)] 4 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 64)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
  exact arrived now (by xgo_midway)

set_option maxRecDepth 65536 in
/-- The line for a block that starts a side chain. It has the hash and the height
of the last common block. -/
theorem leads_logFork (rt : Runtime G)
    (parts : Linked G.p BtcdAcceptAMD64.image m) (types : BtcdTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (logger : InfoLogger G S 0xfc67d0#64 t o j)
    (ready : Ready G S u m₀ rs [] (G.deep + 816 + 256) cost) (mid : Midway G 248 u m₀ q m)
    (now : Now G.base S ⟨u 4 + 18446744073709551360#64, logRanges u, 6 * G.fee, m⟩
      (u 4 + 18446744073709551360#64) (G.deep + 816) (logRanges u)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: logRanges u) [] (6 * G.fee) m)
    (chain : ChainAt G.base S a (x :: l)) (chain' : ChainAt G.base S c (y :: l'))
    (node : readLE m (u 4 + 18446744073709551512#64) 8 = a)
    (fork : readLE m (u 4 + 18446744073709551528#64) 8 = c)
    (place : readLE m (u 4 + 18446744073709551520#64) 8 = c + 16#64) :
    Leads G.p G.lib ⟨0x7a4a68#64, q, g, m, fs⟩ (Arrived G 0x7a4d02#64 fs
      (u 4 + 18446744073709551360#64) 248 u m₀ m (logRanges u) (6 * G.fee)) := by
  have flag := rt.flag
  have own : Within S.I (0x9de900#64, 48) := four.own
  have size : readLE S.start 0x9de900#64 8 = 64#64 := four.read 0 8 64 (by decide)
  have own' : Within S.I (0xa17480#64, 48) := types.hash.own
  have size' : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfc67d0#64 8 = t := logger.table
  have object : readLE S.start 0xfc67d8#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  have shown₂ : Shown (reads G.p) _ _ := chain'.1.shown
  have own₂ := chain'.1.own
  replace ready := ready.bare
  delta logRanges at now ⊢
  xgo_resume 248
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 64 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  xgo_run
  xgo_meet 0x7a4abf [0, 2] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7a4aff [0, 2] with q₅ heap
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  xgo_run
  xgo_meet 0x7a4b43 [0, 2] with q₇ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₈ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_meet 0x7a4b83 [0, 7] with q₉ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 32), (q₄ 0, 4), (q₆ 0, 32), (q₈ 0, 4)] 4 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 64)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
  xgo_run 1634
  exact arrived now (by xgo_midway)

set_option maxRecDepth 65536 in
/-- The line for a block that makes a side chain longer. -/
theorem leads_logExtend (rt : Runtime G)
    (parts : Linked G.p BtcdAcceptAMD64.image m) (types : BtcdTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (logger : InfoLogger G S 0xfc67d0#64 t o j)
    (ready : Ready G S u m₀ rs [] (G.deep + 816 + 256) cost) (mid : Midway G 248 u m₀ q m)
    (now : Now G.base S ⟨u 4 + 18446744073709551360#64, logRanges u, 6 * G.fee, m⟩
      (u 4 + 18446744073709551360#64) (G.deep + 816) (logRanges u)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: logRanges u) [] (6 * G.fee) m)
    (chain : ChainAt G.base S a (x :: l)) (chain' : ChainAt G.base S c (y :: l'))
    (node : readLE m (u 4 + 18446744073709551512#64) 8 = a)
    (fork : readLE m (u 4 + 18446744073709551528#64) 8 = c)
    (place : readLE m (u 4 + 18446744073709551520#64) 8 = c + 16#64) :
    Leads G.p G.lib ⟨0x7a4bb4#64, q, g, m, fs⟩ (Arrived G 0x7a4d02#64 fs
      (u 4 + 18446744073709551360#64) 248 u m₀ m (logRanges u) (6 * G.fee)) := by
  have flag := rt.flag
  have own : Within S.I (0x9de900#64, 48) := four.own
  have size : readLE S.start 0x9de900#64 8 = 64#64 := four.read 0 8 64 (by decide)
  have own' : Within S.I (0xa17480#64, 48) := types.hash.own
  have size' : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfc67d0#64 8 = t := logger.table
  have object : readLE S.start 0xfc67d8#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := chain.1.shown
  have own₁ := chain.1.own
  have shown₂ : Shown (reads G.p) _ _ := chain'.1.shown
  have own₂ := chain'.1.own
  replace ready := ready.bare
  delta logRanges at now ⊢
  xgo_resume 248
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 64 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := (now.input (r := (a + 16#64, 32)) (own₁.part (by region))).input
    (r := (c + 16#64, 32)) (own₂.part (by region))
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  xgo_run
  xgo_meet 0x7a4c12 [0, 2] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7a4c52 [0, 2] with q₅ heap
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with q₆ heap ⟨fresh₃, obj₃, copy'⟩
  xgo_run
  xgo_meet 0x7a4c96 [0, 2] with q₇ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₈ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_meet 0x7a4cd6 [0, 7] with q₉ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 32), (q₄ 0, 4), (q₆ 0, 32), (q₈ 0, 4)] 4 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 64)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.hash obj₂.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.hash obj₃.toShown (by region))
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
  exact arrived now (by xgo_midway)

end BtcLean.Impl.ISA.X86.Chain
