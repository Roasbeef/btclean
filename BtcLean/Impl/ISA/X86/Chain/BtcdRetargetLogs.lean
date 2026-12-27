import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.X86.Chain.BtcdNetwork
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.LogTypes

/-!
  # The log lines of the difficulty adjustment in btcd on x86-64

  btcd prints four lines about each new target. The code allocates the
  arguments and calls the logger. The lines do not change the result.

  Checked claims:
  * `leads_logHeight`: calcNextRequiredDifficulty returns the target that it
    has in RAX before it prints the first line.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Big Given NetworkAt NodeAt Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {f g : Flags} {fs : Word}
  {t o j a w b d v : Word} {cost len cap n : Nat} {z : Int} {h : BlockHeader}

set_option maxRecDepth 65536 in
/-- The code that prints the timespans. It is the last part of the function. -/
private theorem leads_logTimespans (rt : Runtime G) (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (logger : Logger G S 0xfb1620#64 t o j)
    (net : NetworkAt G.base S a p)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] [] (5 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (word : readLE heap (r 4 + 18446744073709551316#64) 4 = w) :
    Leads G.p G.lib ⟨0x7b3eb7#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        q 0 = BitVec.setWidth 64 (BitVec.setWidth 32 w) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x9d2040#64, 48) := types.three.own
  have size : readLE S.start 0x9d2040#64 8 = 48#64 := types.three.read 0 8 48 (by decide)
  have shown' : Shown (reads G.p) 8 (0xb06c30#64, 72) := tables.chain.shown
  have own' : Within S.I (0xb06c30#64, 72) := tables.chain.constant.own
  have params : readLE S.start 0xb06c50#64 8 = 0x7c5ec0#64 :=
    tables.chain.constant.read 32 8 0x7c5ec0 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have field₁ := net.field
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₂ : Shown (reads G.p) _ _ := table.shown
  have own₂ := table.own
  xgo_resume 352
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  xgo_run
  xgo_run
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 48 8 with v heap ⟨fresh, obj, zeros⟩
  xgo_run
  xgo_call rt.convT64 _ _ _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7b3f36 [0, 9] with u₂ heap
  xgo_run
  xgo_call rt.convT64 _ _ _ _ _ with u₃ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_meet 0x7b3f77 [0, 2] with u₄ heap
  xgo_run
  xgo_call rt.convT64 _ _ _ _ _ with u₅ heap ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  xgo_run
  xgo_meet 0x7b3fbb [0, 7] with u₆ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(u₁ 0, 8), (u₃ 0, 8), (u₅ 0, 8)] 3 with v heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 48)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inr ⟨rfl, by region, by region⟩
    · exact .inr ⟨rfl, by region, by region⟩
    · exact .inr ⟨rfl, by region, by region⟩
  xgo_run
  xgo_return
  exact ⟨trivial, trivial, trivial⟩

set_option maxRecDepth 65536 in
/-- The code that prints the new target. -/
private theorem leads_logNew (rt : Runtime G) (big : BigLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfb1620#64 t o j) (net : NetworkAt G.base S a p)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] [] (11 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (word : readLE heap (r 4 + 18446744073709551316#64) 4 = w) :
    Leads G.p G.lib ⟨0x7b3e02#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        q 0 = BitVec.setWidth 64 (BitVec.setWidth 32 w) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x9d1f20#64, 48) := types.two.own
  have size : readLE S.start 0x9d1f20#64 8 = 32#64 := types.two.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  xgo_resume 352
  xgo_run
  xgo_call leads_compactToBig rt big work ints.bigInt ints.word with q heap
    ⟨d, len, cap, fresh, fresh', obj, slice, one, value, few⟩
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with v heap ⟨fresh₁, obj₁, zeros⟩
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace value : Big heap (q 0) d len cap _ := value.same (by region) (by region)
  xgo_run
  xgo_meet 0x7b3e7c [0, 2 ↦ q 0, 7] with u₂ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(u₁ 0, 4), (q 0, 32), (d, 8 * cap)] 2 with v' heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.big d len cap _ (by region) (by region)
        (value.same (by region) (by region)) few (by region))
  refine leads_logTimespans rt code context tables types logger net ready ?_ ?_ spill ?_ ?_ ?_
  · xgo_midway
  · go_state
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that prints the old target. -/
private theorem leads_logOld (rt : Runtime G) (big : BigLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfb1620#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] []
      (14 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (off : Away (r 4 + 18446744073709551256#64, 360) [(b, 32), (d, 8 * cap)])
    (obj : Shown (reads G.p) 8 (b, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (target : readLE heap (r 4 + 18446744073709551464#64) 8 = b)
    (word : readLE heap (r 4 + 18446744073709551316#64) 4 = w) :
    Leads G.p G.lib ⟨0x7b3d45#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        q 0 = BitVec.setWidth 64 (BitVec.setWidth 32 w) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x9d1f20#64, 48) := types.two.own
  have size : readLE S.start 0x9d1f20#64 8 = 32#64 := types.two.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := node.shown
  have own₁ := node.own
  have bits := node.bits
  have shown₂ : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own₂ : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0xb04ef8#64 8 = 0x7a2720#64 :=
    tables.blockNode.constant.read 24 8 0x7a2720 (by decide)
  xgo_resume 352
  xgo_run
  xgo_run
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨fresh₁, obj₁, zeros⟩
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7b3dc6 [0, 2 ↦ b, 7] with u₂ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(u₁ 0, 4), (b, 32), (d, 8 * cap)] 2 with v' heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.big d len cap _ (by region) (by region)
        (value.same (by region) (by region)) few (by region))
  refine leads_logNew rt big work code context tables types ints logger net ready ?_ ?_ spill ?_
    ?_ ?_
  · xgo_midway
  · go_state
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that prints the height and all that follows. The first word on
the stack below the arguments has the new target. -/
theorem leads_logHeight (rt : Runtime G) (big : BigLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfb1620#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] []
      (17 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (off : Away (r 4 + 18446744073709551256#64, 360) [(b, 32), (d, 8 * cap)])
    (obj : Shown (reads G.p) 8 (b, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (target : readLE heap (r 4 + 18446744073709551464#64) 8 = b)
    : Leads G.p G.lib ⟨0x7b3cb1#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = bitsOf (u 0) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x9d1e60#64, 48) := types.one.own
  have size : readLE S.start 0x9d1e60#64 8 = 16#64 := types.one.read 0 8 16 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfb1620#64 8 = t := logger.table
  have object : readLE S.start 0xfb1628#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ : Shown (reads G.p) _ _ := node.shown
  have own₁ := node.own
  have height := node.height
  have shown₂ : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own₂ : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0xb04f00#64 8 = 0x7a2700#64 :=
    tables.blockNode.constant.read 32 8 0x7a2700 (by decide)
  xgo_resume 352
  xgo_run
  xgo_run
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 16 8 with q heap ⟨fresh₁, obj₁, zeros⟩
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  xgo_run
  xgo_meet 0x7b3d19 [0, 7] with u₂ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(u₁ 0, 4)] 1 with v' heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.number _ 4 (by decide) box₁ (by region))
  have low : ∀ q : Nat → Word, q 0 = BitVec.setWidth 64 (BitVec.setWidth 32 (u 0)) →
      bitsOf (q 0) = bitsOf (u 0) := fun q eq => by
    rw [eq, RV64.Chain.bitsOf, RV64.Chain.bitsOf]
    simp only [narrow_wide]
  refine (leads_logOld (m := m) (cost := cost) (len := len) (z := z) rt big work code
    context tables types ints logger net node ready ?_ ?_ spill off obj words ?_ few
    ?_ ?_ ?_ ?_ ?_ rfl).mono
    fun t back => { back with out := ⟨low _ (back.out.1.trans ?_), back.out.2⟩ }
  · xgo_midway
  · go_state
  · exact value.same (by region) (by region)
  all_goals simp only [readMemory, BitVec.ushiftRight_zero, narrow_wide]

end BtcLean.Impl.ISA.X86.Chain
