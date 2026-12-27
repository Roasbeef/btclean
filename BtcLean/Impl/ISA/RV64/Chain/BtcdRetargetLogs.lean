import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.RV64.Chain.BtcdNetwork
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.NextParts

/-!
  # The log lines of the difficulty adjustment in btcd on RV64

  btcd prints four lines about each new target. The code allocates the
  arguments and calls the logger. The lines do not change the result.

  Checked claims:
  * `leads_logHeight`: calcNextRequiredDifficulty returns the target that it
    has in X10 before it prints the first line.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {t o f a w b d v : Word} {cost len cap n : Nat} {z : Int} {h : BlockHeader}

set_option maxRecDepth 65536 in
/-- The code that prints the timespans. It is the last part of the function. -/
private theorem leads_logTimespans (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (logger : Logger G S 0xa77560#64 t o f)
    (net : NetworkAt G S a p)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] [] (5 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (word : readLE heap (r 2 + 18446744073709551308#64) 4 = w) :
    Leads G.p G.lib ⟨0x2e8646#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        q 10 = w ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x4aad40#64, 48) := types.three.own
  have size : readLE S.start 0x4aad40#64 8 = 48#64 := types.three.read 0 8 48 (by decide)
  have shown' : Shown G.p.readable 8 (0x5dc268#64, 72) := tables.chain.shown
  have own' : Within S.I (0x5dc268#64, 72) := tables.chain.constant.own
  have params : readLE S.start 0x5dc288#64 8 = 0x2f6f60#64 :=
    tables.chain.constant.read 32 8 0x2f6f60 (by decide)
  have shown₁ := net.shown
  have field₁ := net.field
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₂ := table.shown
  have own₂ := table.own
  have still := now.world.still
  have skirts := now.skirts
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa77560#64 8 = t := logger.table
  have object : readLE S.start 0xa77568#64 8 = o := logger.object
  have method := logger.method
  go_run
  go_run
  go_call rt.newObject _ _ _ 48 8 with v heap ⟨fresh, obj, zeros⟩
  go_run
  go_call rt.convT64 _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e8692 [6, 10] with u₂ heap
  go_run
  go_call rt.convT64 _ _ _ with u₃ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_meet 0x2e86c6 [6, 10] with u₄ heap
  go_run
  go_call rt.convT64 _ _ _ with u₅ heap ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  go_run
  go_meet 0x2e86fe [13, 10] with u₆ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.debugf _ _ _ [(u₁ 10, 8), (u₃ 10, 8), (u₅ 10, 8)] 3 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 48)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inr ⟨rfl, by region, by region⟩
    · exact .inr ⟨rfl, by region, by region⟩
    · exact .inr ⟨rfl, by region, by region⟩
  go_run
  go_return
  exact ⟨trivial, trivial, trivial⟩

set_option maxRecDepth 65536 in
/-- The code that prints the new target. -/
private theorem leads_logNew (rt : Runtime G) (big : BigLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa77560#64 t o f) (net : NetworkAt G S a p)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] [] (11 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (word : readLE heap (r 2 + 18446744073709551308#64) 4 = w) :
    Leads G.p G.lib ⟨0x2e85b0#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        q 10 = w ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x4aac20#64, 48) := types.two.own
  have size : readLE S.start 0x4aac20#64 8 = 32#64 := types.two.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa77560#64 8 = t := logger.table
  have object : readLE S.start 0xa77568#64 8 = o := logger.object
  have method := logger.method
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call leads_compactToBig rt big jumps work ints.bigInt ints.word with q heap
    ⟨d, len, cap, fresh, fresh', obj, slice, one, value, few⟩
  go_run
  go_call rt.newObject _ _ _ 32 8 with v heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_call rt.convT32 _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace value : Big heap (q 10) d len cap _ := value.same (by region) (by region)
  go_run
  go_meet 0x2e860e [5 ↦ q 10, 10, 13] with u₂ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.debugf _ _ _ [(u₁ 10, 4), (q 10, 32), (d, 8 * cap)] 2 with v' heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.big d len cap _ (by region) (by region)
        (value.same (by region) (by region)) few (by region))
  refine leads_logTimespans rt jumps context parts tables types logger net ?_ frame spill link
    thread' (by assumption) (by assumption) ?_ ?_ ?_ ?_
  · go_state
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that prints the old target. -/
private theorem leads_logOld (rt : Runtime G) (big : BigLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa77560#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] []
      (14 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (off : Away (r 2 + 18446744073709551248#64, 368) [(b, 32), (d, 8 * cap)])
    (obj : Shown G.p.readable 8 (b, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (target : readLE heap (r 2 + 18446744073709551472#64) 8 = b)
    (word : readLE heap (r 2 + 18446744073709551308#64) 4 = w) :
    Leads G.p G.lib ⟨0x2e8516#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        q 10 = w ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x4aac20#64, 48) := types.two.own
  have size : readLE S.start 0x4aac20#64 8 = 32#64 := types.two.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa77560#64 8 = t := logger.table
  have object : readLE S.start 0xa77568#64 8 = o := logger.object
  have method := logger.method
  have shown₁ := node.shown
  have own₁ := node.own
  have bits := node.bits
  have shown₂ : Shown G.p.readable 8 (0x5db848#64, 64) := tables.blockNode.shown
  have own₂ : Within S.I (0x5db848#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0x5db860#64 8 = 0x2dad80#64 :=
    tables.blockNode.constant.read 24 8 0x2dad80 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_run
  go_call rt.newObject _ _ _ 32 8 with q heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_call rt.convT32 _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e8578 [5 ↦ b, 10, 13] with u₂ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.debugf _ _ _ [(u₁ 10, 4), (b, 32), (d, 8 * cap)] 2 with v' heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.number _ 4 (by decide) box₁ (by region))
    · exact .inl (.big d len cap _ (by region) (by region)
        (value.same (by region) (by region)) few (by region))
  refine leads_logNew rt big jumps work context parts tables types ints logger net ?_ frame spill
    link thread' (by assumption) (by assumption) ?_ ?_ ?_ ?_
  · go_state
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that prints the height and all that follows. The first word on
the stack below the arguments has the new target. -/
theorem leads_logHeight (rt : Runtime G) (big : BigLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa77560#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] []
      (17 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (off : Away (r 2 + 18446744073709551248#64, 368) [(b, 32), (d, 8 * cap)])
    (obj : Shown G.p.readable 8 (b, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (target : readLE heap (r 2 + 18446744073709551472#64) 8 = b)
    : Leads G.p G.lib ⟨0x2e8482#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = bitsOf (u 10) ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x4aab60#64, 48) := types.one.own
  have size : readLE S.start 0x4aab60#64 8 = 16#64 := types.one.read 0 8 16 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa77560#64 8 = t := logger.table
  have object : readLE S.start 0xa77568#64 8 = o := logger.object
  have method := logger.method
  have shown₁ := node.shown
  have own₁ := node.own
  have height := node.height
  have shown₂ : Shown G.p.readable 8 (0x5db848#64, 64) := tables.blockNode.shown
  have own₂ : Within S.I (0x5db848#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0x5db868#64 8 = 0x2dad70#64 :=
    tables.blockNode.constant.read 32 8 0x2dad70 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_run
  go_call rt.newObject _ _ _ 16 8 with q heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_call rt.convT32 _ _ _ with u₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_meet 0x2e84ec [10, 13] with u₂ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.debugf _ _ _ [(u₁ 10, 4)] 1 with v' heap ⟨⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.number _ 4 (by decide) box₁ (by region))
  have low : ∀ q : Nat → Word, q 10 = BitVec.setWidth 64 (BitVec.setWidth 32 (u 10)) →
      bitsOf (q 10) = bitsOf (u 10) := fun q eq => by
    rw [eq, bitsOf, bitsOf]
    simp only [narrow_wide]
  refine (leads_logOld (m := m) (cost := cost) (len := len) (z := z) rt big jumps work code
    context parts tables types ints logger net node ?_ frame spill link thread' off obj words ?_ few
    (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ rfl).mono
    fun t back => { back with out := ⟨low _ (back.out.1.trans ?_), back.out.2⟩ }
  · go_state
  · exact value.same (by region) (by region)
  all_goals simp only [readMemory, BitVec.ushiftRight_zero]

end BtcLean.Impl.ISA.RV64.Chain
