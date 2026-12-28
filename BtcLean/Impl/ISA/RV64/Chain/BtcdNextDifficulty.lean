import BtcLean.Impl.ISA.RV64.Chain.BtcdNextPeriod
import BtcLean.Impl.ISA.RV64.Chain.NextWork

/-!
  # calcNextRequiredDifficulty in btcd on RV64

  Every header has the target that follows from the blocks before it. Inside a
  period it is the target of the last block. On a test network a late block may
  have the lowest difficulty. At the end of a period the target follows from the
  duration of the period.

  Checked claims:
  * `leads_nextDifficulty`: the function returns the bits of
    `getNextWorkRequired` and no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {t o f a v : Word} {cost : Nat} {h : BlockHeader} {l : List BlockHeader} {time : UInt32}

/-- The bits of the next block inside a period. -/
def insideBits (p : PowParams) (h : BlockHeader) (l : List BlockHeader) (time : UInt32) : UInt32 :=
  if p.allowMinDifficultyBlocks then
    if h.time.toNat + p.targetSpacing * 2 < time.toNat then p.powLimitCompact
    else testNetBits p (h :: l)
  else h.bits

/-- Go counts seconds from the year 1. -/
private theorem unix_word (n : Nat) :
    18446744011573954816#64 + BitVec.ofNat 64 (n + epoch) = BitVec.ofNat 64 n := by
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc,
    show 18446744011573954816#64 + BitVec.ofNat 64 epoch = 0#64 from rfl, BitVec.zero_add]

set_option maxRecDepth 65536 in
/-- The code for a block inside a period. -/
private theorem leads_inside (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (net : NetworkAt G S a p) (chain : ChainAt G S v (h :: l))
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] [] (29 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (nanos : readLE heap (r 2 + 18446744073709551416#64) 8 = 0#64)
    (seconds : readLE heap (r 2 + 18446744073709551424#64) 8 =
      BitVec.ofNat 64 (time.toNat + epoch)) :
    Leads G.p G.lib ⟨0x2ebbea#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = insideBits p h l time ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0x5edb40#64 8 = 0x2dd208#64 :=
    tables.blockNode.constant.read 24 8 0x2dd208 (by decide)
  have nodeHeight : readLE S.start 0x5edb48#64 8 = 0x2dd1f8#64 :=
    tables.blockNode.constant.read 32 8 0x2dd1f8 (by decide)
  have nodeTime : readLE S.start 0x5edb60#64 8 = 0x2dd218#64 :=
    tables.blockNode.constant.read 56 8 0x2dd218 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0x5ee560#64 8 = 0x2fc9a0#64 :=
    tables.chain.constant.read 24 8 0x2fc9a0 (by decide)
  have params : readLE S.start 0x5ee568#64 8 = 0x2fc990#64 :=
    tables.chain.constant.read 32 8 0x2fc990 (by decide)
  have own₃ : Within S.I (0x5e2b68#64, 8) := tables.billionInverse.constant.own
  have shown₃ : Shown G.p.readable 8 (0x5e2b68#64, 8) := tables.billionInverse.shown
  have inverse : readLE S.start 0x5e2b68#64 8 = 0x44b82fa09b5a52cc#64 :=
    tables.billionInverse.constant.read 0 8 0x44b82fa09b5a52cc (by decide)
  have shown₁ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have one := net.some
  have few := net.few
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₄ := table.shown
  have own₄ := table.own
  have minimum := table.minimum
  have limit := table.bits
  have shown₅ := chain.1.shown
  have own₅ := chain.1.own
  have stamp := chain.1.time
  have bits := chain.1.bits
  have still := now.world.still
  have skirts := now.skirts
  rw [insideBits]
  go_run
  cases easy : p.allowMinDifficultyBlocks with
  | false =>
    rw [easy, flagWord, ite_eq_right Bool.false_ne_true] at minimum
    go_run
    go_run
    go_return
    rw [bitsOf_ofNat]
    exact ⟨rfl, trivial, trivial⟩
  | true =>
    have late := table.late easy
    rw [easy, flagWord, ite_eq_left rfl] at minimum
    go_run
    go_run
    have spacing : p.targetSpacing * 2 < 2 ^ 32 := by
      have := net.some
      have small := table.small
      have := Nat.div_mul_le_self p.targetTimespan p.targetSpacing
      have := Nat.le_mul_of_pos_left p.targetSpacing net.some
      rw [PowParams.interval] at this
      omega
    have early := h.time.toNat_lt
    have late' := time.toNat_lt
    rw [BitVec.mul_comm (BitVec.signExtend 128 _), seconds_word spacing, seconds_sign spacing,
      BitVec.sub_zero] at code context parts ⊢
    go_run
    rw [unix_word, ← BitVec.ofNat_add]
    by_cases next : time.toNat ≤ p.targetSpacing * 2 + h.time.toNat
    · rw [ite_eq_left ((count_le (by omega) (by omega)).mpr next)]
      go_run
      go_call leads_testNetDifficulty (l := h :: l) (p := p) code context tables with q₁ heap found
      · exact ⟨chain, (ite_eq_right (by cases ·)).symm⟩
      go_run
      go_return
      rw [ite_true, ite_eq_right (by omega)]
      exact ⟨found, trivial, trivial⟩
    · rw [ite_eq_right fun le => next ((count_le (by omega) (by omega)).mp le)]
      go_run
      go_run
      go_return
      rw [bitsOf_ofNat, ite_true, ite_eq_left (by omega)]
      exact ⟨rfl, trivial, trivial⟩

set_option maxRecDepth 65536 in
/-- calcNextRequiredDifficulty returns the bits of the next block. -/
theorem leads_nextDifficulty (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (work : Linked G.p BtcdWorkRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m) (context : Linked G.p BtcdContextRV64.image m)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f)
    (ready : Ready G S r m [(r 2 + 8#64, 56)] [] (G.deep + 128 + 368) (29 * G.fee + 1088))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (chain : CtxAt G S (r 10) (r 11) (h :: l))
    (nanos : r 12 = 0#64) (seconds : r 13 = BitVec.ofNat 64 (time.toNat + epoch))
    (at_ : r 15 = chainTable) (net : NetworkAt G S (r 16) p) (some : 0 < p.powLimit)
    (bounds : p.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h :: l, (p.deriveTarget x.bits).isSome)
    (fixed : p.noRetargeting = true → ∀ x ∈ h :: l, x.bits = p.powLimitCompact) :
    Leads G.p G.lib ⟨btcdRV64NextDifficultyBase, r, m⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] (29 * G.fee + 1088)
        fun q _ => p.getNextWorkRequired l.length (h :: l) time = .some (bitsOf (q 10)) ∧
          q 11 = 0#64 ∧ q 12 = 0#64) := by
  have parts := next_parts code
  have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0x5edb40#64 8 = 0x2dd208#64 :=
    tables.blockNode.constant.read 24 8 0x2dd208 (by decide)
  have nodeHeight : readLE S.start 0x5edb48#64 8 = 0x2dd1f8#64 :=
    tables.blockNode.constant.read 32 8 0x2dd1f8 (by decide)
  have nodeTime : readLE S.start 0x5edb60#64 8 = 0x2dd218#64 :=
    tables.blockNode.constant.read 56 8 0x2dd218 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0x5ee560#64 8 = 0x2fc9a0#64 :=
    tables.chain.constant.read 24 8 0x2fc9a0 (by decide)
  have params : readLE S.start 0x5ee568#64 8 = 0x2fc990#64 :=
    tables.chain.constant.read 32 8 0x2fc990 (by decide)
  have own₃ : Within S.I (0x5e2b68#64, 8) := tables.billionInverse.constant.own
  have shown₃ : Shown G.p.readable 8 (0x5e2b68#64, 8) := tables.billionInverse.shown
  have inverse : readLE S.start 0x5e2b68#64 8 = 0x44b82fa09b5a52cc#64 :=
    tables.billionInverse.constant.read 0 8 0x44b82fa09b5a52cc (by decide)
  have shown₁ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have one := net.some
  have few := net.few
  have table := net.params
  generalize ptr : readLE S.start (r 16 + 48#64) 8 = q at table
  have shown₄ := table.shown
  have own₄ := table.own
  have never := table.fixed
  have minimum := table.minimum
  have limit := table.bits
  obtain ⟨chain, eq⟩ := chain
  rw [ite_eq_right (by cases ·)] at eq
  have shown₅ := chain.1.shown
  have own₅ := chain.1.own
  have height := chain.1.height
  have stamp := chain.1.time
  have bits := chain.1.bits
  have low := chain.1.low
  go_start 368
  go_run
  cases never' : p.noRetargeting with
  | true =>
    rw [never', flagWord, ite_eq_left rfl] at never
    go_run
    go_run
    go_run
    go_return
    rw [bitsOf_ofNat]
    exact ⟨nextWork_fixed one never' (fixed never') time, trivial, trivial⟩
  | false =>
    rw [never', flagWord, ite_eq_right Bool.false_ne_true] at never
    go_run
    go_run
    go_run
    rw [height_signed few, ite_eq_right (count_ne_zero (by omega) one)]
    go_run
    rw [height_signed (by omega : l.length < 2 ^ 31)] at jumps work code context parts ⊢
    rw [show BitVec.ofNat 64 l.length + 1#64 = BitVec.ofNat 64 (l.length + 1) from
        (BitVec.ofNat_add ..).symm, remainder_word low one few]
    have less := Nat.mod_lt (l.length + 1) one
    by_cases boundary : (l.length + 1) % p.interval = 0
    · obtain ⟨h', first, mem⟩ := period_first (h := h) one boundary
      have good : (p.deriveTarget (if p.enforceBip94 then h'.bits else h.bits)).isSome := by
        split
        · exact valid _ mem
        · exact valid _ (.head _)
      obtain ⟨pos, fits, -⟩ := compactBig_valid bounds.2.2.1 good
      rw [boundary, ite_eq_left rfl, PowParams.getNextWorkRequired_of_boundary p boundary, first,
        Option.map_some, ← nextWork_period bounds never' good]
      refine (leads_period (m := m) (cost := 29 * G.fee + 1088) (v := r 11) (a := r 16) rt big math
        jumps work code context parts tables types ints logger net chain ?_ frame spill link thread
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ some boundary first pos fits).mono
        fun t back => { back with out := ⟨congrArg _ back.out.1.symm, back.out.2⟩ }
      · go_state
      all_goals simp only [↓readPut, readMemory]
    · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      have rule : p.getNextWorkRequired l.length (h :: l) time = .some (insideBits p h l time) := by
        rw [PowParams.getNextWorkRequired, ite_eq_left boundary, insideBits, nextWork_walk]
        split
        · split <;> rfl
        · rfl
      rw [rule]
      refine (leads_inside (m := m) (time := time) (cost := 29 * G.fee + 1088) (v := r 11)
        (a := r 16) code context parts tables net chain ?_ frame spill link thread
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
        fun t back => { back with out := ⟨congrArg _ back.out.1.symm, back.out.2⟩ }
      · go_state
      all_goals simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
