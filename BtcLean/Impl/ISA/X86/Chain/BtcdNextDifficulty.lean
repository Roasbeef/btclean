import BtcLean.Impl.ISA.X86.Chain.BtcdNextPeriod
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextDifficulty
import BtcLean.Impl.ISA.X86.Chain.BtcdTestNetDifficulty
import BtcLean.Impl.ISA.X86.Chain.Go.Divisor
import BtcLean.Impl.ISA.X86.Chain.SecondsWord

/-!
  # calcNextRequiredDifficulty in btcd on x86-64

  Every header has the target that follows from the blocks before it. Inside a
  period it is the target of the last block. On a test network a late block may
  have the lowest difficulty. At the end of a period the target follows from the
  duration of the period.

  Checked claims:
  * `leads_nextDifficulty`: the function returns the bits of
    `getNextWorkRequired` and no error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Given NetworkAt Now count_le count_ne_zero epoch flagWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {f g : Flags} {fs : Word}
  {t o j a v : Word} {cost : Nat} {h : BlockHeader} {l : List BlockHeader} {time : UInt32}

/-- Go counts seconds from the year 1. -/
private theorem unix_word (n : Nat) :
    18446744011573954816#64 + BitVec.ofNat 64 (n + epoch) = BitVec.ofNat 64 n := by
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc,
    show 18446744011573954816#64 + BitVec.ofNat 64 epoch = 0#64 from rfl, BitVec.zero_add]

set_option maxRecDepth 65536 in
/-- The code for a block inside a period. -/
private theorem leads_inside (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (net : NetworkAt G.base S a p) (chain : ChainAt G.base S v (h :: l))
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] []
        (29 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (nanos : readLE heap (r 4 + 18446744073709551408#64) 8 = 0#64)
    (seconds : readLE heap (r 4 + 18446744073709551416#64) 8 =
      BitVec.ofNat 64 (time.toNat + epoch)) :
    Leads G.p G.lib ⟨0x7b372d#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = insideBits p h l time ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have shown : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0xb04ef8#64 8 = 0x7a2720#64 :=
    tables.blockNode.constant.read 24 8 0x7a2720 (by decide)
  have nodeHeight : readLE S.start 0xb04f00#64 8 = 0x7a2700#64 :=
    tables.blockNode.constant.read 32 8 0x7a2700 (by decide)
  have nodeTime : readLE S.start 0xb04f18#64 8 = 0x7a2740#64 :=
    tables.blockNode.constant.read 56 8 0x7a2740 (by decide)
  have shown₂ : Shown (reads G.p) 8 (0xb06c30#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0xb06c30#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0xb06c48#64 8 = 0x7c5ee0#64 :=
    tables.chain.constant.read 24 8 0x7c5ee0 (by decide)
  have params : readLE S.start 0xb06c50#64 8 = 0x7c5ec0#64 :=
    tables.chain.constant.read 32 8 0x7c5ec0 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have one := net.some
  have few := net.few
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₄ : Shown (reads G.p) _ _ := table.shown
  have own₄ := table.own
  have minimum := table.minimum
  have limit := table.bits
  have shown₅ : Shown (reads G.p) _ _ := chain.1.shown
  have own₅ := chain.1.own
  have stamp := chain.1.time
  have bits := chain.1.bits
  xgo_resume 352
  rw [insideBits]
  xgo_run
  cases easy : p.allowMinDifficultyBlocks with
  | false =>
    rw [easy, flagWord, ite_eq_right Bool.false_ne_true] at minimum
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    xgo_return
    rw [narrow_ofNat, wide_small (UInt32.toNat_lt _), bitsOf_ofNat]
    exact ⟨rfl, trivial, trivial⟩
  | true =>
    have late := table.late easy
    rw [easy, flagWord, ite_eq_left rfl] at minimum
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    have spacing : p.targetSpacing * 2 < 2 ^ 32 := by
      have := net.some
      have small := table.small
      have := Nat.div_mul_le_self p.targetTimespan p.targetSpacing
      have := Nat.le_mul_of_pos_left p.targetSpacing net.some
      rw [PowParams.interval] at this
      omega
    have early := h.time.toNat_lt
    have late' := time.toNat_lt
    rw [seconds_high spacing, seconds_sign spacing, BitVec.sub_zero] at code context ⊢
    xgo_run
    rw [unix_word, ← BitVec.ofNat_add]
    by_cases next : time.toNat ≤ p.targetSpacing * 2 + h.time.toNat
    · rw [ite_eq_left ((count_le (by omega) (by omega)).mpr next)]
      xgo_run
      xgo_call leads_testNetDifficulty (l := h :: l) (p := p) code context tables with q₁ heap found
      · exact ⟨chain, (ite_eq_right (by cases ·)).symm⟩
      xgo_run
      xgo_return
      rw [ite_true, ite_eq_right (by omega)]
      exact ⟨found, trivial, trivial⟩
    · rw [ite_eq_right fun le => next ((count_le (by omega) (by omega)).mp le)]
      xgo_run
      xgo_run
      xgo_run
      xgo_return
      rw [narrow_ofNat, wide_small (UInt32.toNat_lt _), bitsOf_ofNat, ite_true,
        ite_eq_left (by omega)]
      exact ⟨rfl, trivial, trivial⟩

set_option maxRecDepth 65536 in
/-- calcNextRequiredDifficulty returns the bits of the next block. -/
theorem leads_nextDifficulty (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image m)
    (code : Linked G.p BtcdHeaderAMD64.image m) (context : Linked G.p BtcdContextAMD64.image m)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfb1620#64 t o j)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) (29 * G.fee + 1088))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (chain : CtxAt G S (r 0) (r 3) (h :: l))
    (nanos : r 1 = 0#64) (seconds : r 7 = BitVec.ofNat 64 (time.toNat + epoch))
    (at_ : r 8 = chainTable) (net : NetworkAt G.base S (r 9) p) (some : 0 < p.powLimit)
    (bounds : p.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h :: l, (p.deriveTarget x.bits).isSome)
    (fixed : p.noRetargeting = true → ∀ x ∈ h :: l, x.bits = p.powLimitCompact) :
    Leads G.p G.lib ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] (29 * G.fee + 1088)
        fun q _ => p.getNextWorkRequired l.length (h :: l) time = .some (bitsOf (q 0)) ∧
          q 3 = 0#64 ∧ q 1 = 0#64) := by
  have shown : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0xb04ef8#64 8 = 0x7a2720#64 :=
    tables.blockNode.constant.read 24 8 0x7a2720 (by decide)
  have nodeHeight : readLE S.start 0xb04f00#64 8 = 0x7a2700#64 :=
    tables.blockNode.constant.read 32 8 0x7a2700 (by decide)
  have nodeTime : readLE S.start 0xb04f18#64 8 = 0x7a2740#64 :=
    tables.blockNode.constant.read 56 8 0x7a2740 (by decide)
  have shown₂ : Shown (reads G.p) 8 (0xb06c30#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0xb06c30#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0xb06c48#64 8 = 0x7c5ee0#64 :=
    tables.chain.constant.read 24 8 0x7c5ee0 (by decide)
  have params : readLE S.start 0xb06c50#64 8 = 0x7c5ec0#64 :=
    tables.chain.constant.read 32 8 0x7c5ec0 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have one := net.some
  have few := net.few
  have table := net.params
  generalize ptr : readLE S.start (r 9 + 48#64) 8 = q at table
  have shown₄ : Shown (reads G.p) _ _ := table.shown
  have own₄ := table.own
  have never := table.fixed
  have minimum := table.minimum
  have limit := table.bits
  obtain ⟨chain, eq⟩ := chain
  rw [ite_eq_right (by cases ·)] at eq
  have shown₅ : Shown (reads G.p) _ _ := chain.1.shown
  have own₅ := chain.1.own
  have height := chain.1.height
  have stamp := chain.1.time
  have bits := chain.1.bits
  have low := chain.1.low
  xgo_start 352
  xgo_run
  cases never' : p.noRetargeting with
  | true =>
    rw [never', flagWord, ite_eq_left rfl] at never
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    xgo_return
    rw [narrow_ofNat, wide_small (UInt32.toNat_lt _), bitsOf_ofNat]
    exact ⟨nextWork_fixed one never' (fixed never') time, trivial, trivial⟩
  | false =>
    rw [never', flagWord, ite_eq_right Bool.false_ne_true] at never
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    simp only [narrow_ofNat, wide_small (show l.length < 2 ^ 32 by omega)] at work code context ⊢
    rw [ite_eq_right (divisor_some few one)]
    xgo_run
    rw [ite_eq_right (divisor_plain few)]
    xgo_run
    on_goal 2 => exact .inr (divisor_plain few)
    on_goal 2 => exact divisor_some few one
    simp only [narrow_ofNat]
    rw [show BitVec.ofNat 32 l.length + 1#32 = BitVec.ofNat 32 (l.length + 1) from
        (BitVec.ofNat_add ..).symm, srem_small low few one]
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
      refine (leads_period (m := m) (cost := 29 * G.fee + 1088) (v := r 3) (a := r 9) rt big math
        work code context tables types ints logger net chain ready ?_ ?_ spill
        ?_ ?_ ?_ ?_ some boundary first pos fits).mono
        fun t back => { back with out := ⟨congrArg _ back.out.1.symm, back.out.2⟩ }
      · xgo_midway
      · go_state
      all_goals simp only [readMemory]
    · rw [ite_eq_right (divisor_some (by omega) (by omega))]
      have rule : p.getNextWorkRequired l.length (h :: l) time = .some (insideBits p h l time) := by
        rw [PowParams.getNextWorkRequired, ite_eq_left boundary, insideBits, nextWork_walk]
        split
        · split <;> rfl
        · rfl
      rw [rule]
      refine (leads_inside (m := m) (time := time) (cost := 29 * G.fee + 1088) (v := r 3)
        (a := r 9) code context tables net chain ready ?_ ?_ spill
        ?_ ?_ ?_ ?_ ?_ ?_).mono
        fun t back => { back with out := ⟨congrArg _ back.out.1.symm, back.out.2⟩ }
      · xgo_midway
      · go_state
      all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
