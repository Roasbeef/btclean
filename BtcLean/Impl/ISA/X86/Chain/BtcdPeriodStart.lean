import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.BtcdForced
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.PeriodStates
import BtcLean.Impl.ISA.X86.Chain.PeriodTactic
import BtcLean.Impl.ISA.X86.Chain.ThresholdWalk

/-!
  # The start of btcd's thresholdState on x86-64

  The function first asks whether the fork is on without a vote. Then it asks for the length of
  a period and leaves if there is no full period.

  Checked claims:
  * `leads_periodStart`: the function returns the state, or it goes on with the last block of
    the last full period.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Able ChainAt Given IndexView Now Pool StateView back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite StatesAt VoteSite free_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {t o j : Word}
  {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word}
  {n period threshold cost k : Nat} {F : SoftFork} {d b i p : Word} {l : List BlockHeader}
  {old : List (Word × Nat)} {r : Nat → Word} {m : Memory} {g : Flags} {fs : Word}
  {c : Finmap fun _ : List (BitVec 8) => Nat}

set_option maxRecDepth 65536 in
/-- The function returns early or goes on with the loops. -/
theorem leads_periodStart (libs : PeriodLibs G S V W t o j) (code : VoteCode G m)
    (call : ThresholdCall G S V T f n F d b i p period threshold l r m)
    (ready : Ready G S r m [(r 4 + 8#64, 40), (i + 40#64, 4)] ([(r 7, 16)] ++ old)
      (G.deep + 1280) cost) (cheap : 4 * G.fee ≤ cost)
    (states : StatesAt G.base W T F period threshold m p old c)
    (able : ∀ s ∈ old, Able G.base S s) (apart : ∀ s ∈ old, Away s [(r 4, 8), (r 7, 16)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩ fun s =>
      Returned G ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 40), (i + 40#64, 4)] ++ old) cost
        (fun q heap => q 0 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧
          q 3 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64 ∧ ∀ s ∈ old, Same s m heap) s ∨
      (¬F.Forced l ∧ period ≤ l.length) ∧
        PeriodHead G S W (periodSite S T f n F d b i p period threshold l old cost r) 0 old c r m
          fs (cost - 4 * G.fee) s := by
  obtain ⟨jumps, header, index, work, time⟩ := code
  obtain ⟨site, fork, window, two, few, chain, known, table, ask, shown, own, map, free⟩ := call
  have rt := libs.libs.rt
  have lock := site.lock
  have shown₁ := ask.shown
  have table' : r 1 = 0xb16450#64 := table
  have slots : Shown (reads G.p) 8 (0xb16450#64, 88) := libs.libs.votes.checker.shown
  have slots' : Within S.I (0xb16450#64, 88) := libs.libs.votes.checker.constant.own
  have forced : readLE S.start 0xb16478#64 8 = 0x7cec20#64 :=
    libs.libs.votes.checker.constant.read 40 8 0x7cec20 (by decide)
  have asked : readLE S.start 0xb16498#64 8 = 0x7ced80#64 :=
    libs.libs.votes.checker.constant.read 72 8 0x7ced80 (by decide)
  have pool := ready.pool (l := [(r 7, 16)]) able apart (n := 200) (by omega) rfl
  have ready' := ready.known (l := [(r 7, 16)])
  clear ready able apart
  xgo_start 192
  replace now := now.widen (hs := old)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_pointerForced rt jumps libs.logs libs.logger (d := d) (b := b) (F := F)
    (l := l) with q₁ heap answer
  case call.ask => simpa only [↓readPut] using ask.same (by region)
  by_cases on : F.Forced l
  · rw [ite_eq_left on] at answer
    xgo_run
    refine Leads.mono ?_ fun _ => .inl
    xgo_return
    refine ⟨?_, trivial, free_same free (by region), bytes⟩
    rw [SoftFork.state, ite_eq_left on]
    rfl
  rw [ite_eq_right on] at answer
  have first := bytes
  clear bytes
  xgo_run
  xgo_keep pool leads_pointerWindow jumps (d := d) (b := b) (threshold := threshold) with q₂ heap₂
    answer
  case call.ask => simpa only [↓readPut] using ask.same (by region)
  replace bytes : ∀ s ∈ old, Same s m heap₂ := fun s mem x hit =>
    (bytes s mem x hit).trans (first s mem x hit)
  xgo_run
  cases l with
  | nil =>
    have nil : r 3 = 0#64 := chain
    rw [ite_eq_left nil]
    xgo_run
    refine Leads.mono ?_ fun _ => .inl
    xgo_return
    refine ⟨?_, trivial, free_same free (by region), bytes⟩
    rw [SoftFork.state_nil]
    rfl
  | cons h l =>
    have shown₂ : Shown (reads G.p) _ _ := chain.1.shown
    have own₂ := chain.1.own
    have height := chain.1.height
    have low := chain.1.low
    have small := window.small.1
    rw [ite_eq_right chain.1.some]
    xgo_run
    have up : BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.setWidth 32 (BitVec.ofNat 64 l.length)) + 1#64) =
        BitVec.ofNat 32 (l.length + 1) := by
      rw [narrow_ofNat, wide_small (by omega), ← BitVec.ofNat_add, narrow_ofNat]
    simp only [up, narrow_ofNat (a := period)]
    rw [toInt_small32 (a := l.length + 1) (by omega), toInt_small32 (a := period) (by omega)]
    by_cases below : l.length + 1 < period
    · rw [ite_eq_left (by omega)]
      xgo_run
      refine Leads.mono ?_ fun _ => .inl
      xgo_return
      refine ⟨?_, trivial, free_same free (by region), bytes⟩
      rw [SoftFork.state_below on (by rwa [List.length_cons])]
      rfl
    rw [ite_eq_right (by omega)]
    xgo_run
    have nonzero : BitVec.ofNat 32 period ≠ 0#32 := by
      have := window.some
      intro zero
      have := congrArg BitVec.toNat zero
      rw [toNat_small32 (by omega)] at this
      simp at this
      omega
    rw [narrow_ofNat (a := period), ite_eq_right nonzero]
    xgo_run
    have divisor : BitVec.ofNat 32 period ≠ 4294967295#32 := by
      intro same
      have := congrArg BitVec.toNat same
      rw [toNat_small32 (by omega)] at this
      simp at this
      omega
    try simp only [narrow_ofNat (a := period)]
    rw [ite_eq_right divisor]
    xgo_run
    have under : (l.length + 1) % period < period := Nat.mod_lt _ (by omega)
    have rem : (BitVec.ofNat 32 (l.length + 1)).srem (BitVec.ofNat 32 period) =
        BitVec.ofNat 32 ((l.length + 1) % period) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_srem, toInt_small32 (by omega), toInt_small32 (by omega),
        toInt_small32 (by omega), Int.tmod_eq_emod_of_nonneg (by omega), Int.natCast_emod]
    have left : BitVec.ofNat 32 l.length - BitVec.ofNat 32 ((l.length + 1) % period) =
        BitVec.ofNat 32 (l.length - (l.length + 1) % period) :=
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
    simp only [narrow_ofNat (a := l.length), rem, left]
    rw [toInt_small32 (by omega), ite_eq_right (by omega)]
    xgo_run
    rw [toInt_small32 (by omega), toInt_small32 (by omega), ite_eq_left (by omega)]
    refine leads_startWalk jumps now.world.still (l := h :: l)
      (t := l.length - (l.length + 1) % period) ?_ (by rw [List.length_cons]; omega) ?_
      (by x_side) fun u g' at_u found kept clear => ?_
    · simpa only [↓readPut] using chain
    · simp only [↓readPut]
      exact wide_small (by omega)
    have found' : u 1 = back S (r 3) ((h :: l).length % period) := by
      rw [at_u]
      simp only [↓readPut]
      congr 1
      rw [List.length_cons]
      omega
    xgo_run 230
    refine .done (.inr ⟨⟨on, by rw [List.length_cons]; omega⟩, rfl, rfl, 0#64, 0, 0#64, ?_⟩)
    dsimp only [periodSite]
    have store : Changes [(r 4 + 18446744073709551416#64, 200)] heap₂
      (storeLE 4 heap₂ (r 4 + 18446744073709551492#64)
        (BitVec.setWidth 64 (BitVec.ofNat 32 period))) := by region
    have pool' := pool
    replace pool := pool.stores (fun s mem => now.able s (by
      rw [List.mem_singleton.mp mem]; simp)) store
    replace now := now.empty 0#64
    replace pool := pool.more (qs := [(0#64, 0)]) fun s _ => away_cons
      (fun _ _ other => absurd other (Nat.not_lt_zero _)) away_nil
    simp only [List.cons_append, List.nil_append] at pool
    refine ⟨⟨?_, ?_, ?_, ⟨jumps, header, index, work, time⟩, ?_, ?_, ?_, ?_, ?_,
      ask.same (by region), free_same free (by region), ?_, ?_, ⟨by omega, by omega⟩,
      fun _ lt => absurd lt (Nat.not_lt_zero _), ?_, states.valid,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, ?_, ?_, ?_, ?_, ?_, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    all_goals try simp only [Nat.mul_zero, List.cons_append, List.nil_append]
    case refine_1 => go_state
    case refine_2 => exact pool.less (by region)
    case refine_3 => exact pool.fresh m
    case refine_4 => xgo_midway
    case refine_8 =>
      simp only [readMemory]
      rw [BitVec.ushiftRight_zero, narrow_wide]
      exact wide_small (by omega)
    case refine_9 => exact owned_empty 8
    case refine_10 => exact fun s _ x hit => absurd hit (Nat.not_lt_zero _)
    case refine_11 =>
      exact libs.states.same states.map fun s mem x hit =>
        ((pool'.same (fun _ one => ⟨_, .head _, by
          rw [List.mem_singleton.mp one]; exact .refl⟩) store) s mem x
          hit).trans (bytes s mem x hit)
    case refine_12 =>
      rw [Nat.zero_mul]
      refine Eq.trans ?_ found'
      simp only [↓readPut]
      rw [found', List.length_cons]
      congr 1
      omega
    case refine_15 =>
      simp only [↓readPut]
      exact wide_small (by omega)
    all_goals xperiod_side

end BtcLean.Impl.ISA.X86.Chain
