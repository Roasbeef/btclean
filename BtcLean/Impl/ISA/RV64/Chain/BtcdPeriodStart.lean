import BtcLean.Impl.ISA.RV64.Chain.BtcdForced
import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodStore
import BtcLean.Impl.ISA.RV64.Chain.BtcdTimeWarp
import BtcLean.Impl.ISA.RV64.Chain.PeriodCall
import BtcLean.Impl.ISA.RV64.Chain.PeriodTactic

/-!
  # The start of btcd's thresholdState on RV64

  The function first asks whether the fork is on without a vote. Then it asks for the length of
  a period and leaves if there is no full period.

  Checked claims:
  * `leads_periodStart`: the function returns the state, or it goes on with the last block of
    the last full period.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView}
  {t o g g' : Word} {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word}
  {n period threshold cost k : Nat} {F : SoftFork} {d b i p : Word} {l : List BlockHeader}
  {old : List (Word × Nat)} {r : Nat → Word} {m : Memory}
  {c : Finmap fun _ : List (BitVec 8) => Nat}

set_option maxRecDepth 65536 in
/-- The function returns early or goes on with the loops. -/
theorem leads_periodStart (libs : PeriodLibs G S V W t o g g') (code : VoteCode G m)
    (call : PeriodCall G S V T f n F d b i p period threshold l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] ([(r 13, 16)] ++ old)
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96 + 200) cost) (cheap : 4 * G.fee ≤ cost)
    (states : StatesAt G W T F period threshold m p old c)
    (able : ∀ s ∈ old, Able G S s) (apart : ∀ s ∈ old, Away s [(r 13, 16)])
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStateBase, r, m⟩ fun s =>
      Returned G ⟨btcdRV64ThresholdStateBase, r, m⟩ ([(r 2 + 8#64, 40), (i + 40#64, 4)] ++ old) cost
        (fun q heap => q 10 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧
          q 11 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64 ∧ ∀ s ∈ old, Same s m heap) s ∨
      (¬F.Forced l ∧ period ≤ l.length) ∧
        PeriodHead G S W (periodSite S T f n F d b i p period threshold l old cost r) 0 old c r m
          (cost - 4 * G.fee) s := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  obtain ⟨site, fork, window, two, few, chain, known, table, ask, shown, own, map, free⟩ := call
  have rt := libs.steps.libs.rt
  have lock := site.lock
  have shown₁ := ask.shown
  have table' := libs.steps.libs.votes.checker
  have slots : Shown G.p.readable 8 (0x5ef650#64, 88) := table'.shown
  have slots' : Within S.I (0x5ef650#64, 88) := table'.constant.own
  have forced : readLE S.start 0x5ef678#64 8 = 0x2fdcd8#64 :=
    table'.constant.read 40 8 0x2fdcd8 (by decide)
  have asked : readLE S.start 0x5ef698#64 8 = 0x2fde00#64 :=
    table'.constant.read 72 8 0x2fde00 (by decide)
  have pool := ready.pool able (fun s mem => apart s mem) (n := 200) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  go_start 200
  replace now := now.widen (hs := old)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  go_keep pool leads_forced rt jumps votes libs.steps.logs libs.steps.debug (b := b) (F := F)
    (l := l) with q₁ heap answer
  case call.ask => simpa only [↓readPut] using ask.same (by region)
  by_cases on : F.Forced l
  · rw [ite_eq_left on] at answer
    go_run
    refine Leads.mono ?_ fun _ => .inl
    go_return
    refine ⟨?_, trivial, free_same free (by region), bytes⟩
    rw [SoftFork.state, ite_eq_left on]
    rfl
  rw [ite_eq_right on] at answer
  replace ask := ask.same (m' := heap) (by region)
  have first := bytes
  clear bytes
  go_run
  go_keep pool leads_window votes (b := b) (threshold := threshold) with q₂ heap₂ answer
  go_run
  replace bytes : ∀ s ∈ old, Same s m heap₂ := fun s mem x hit =>
    (bytes s mem x hit).trans (first s mem x hit)
  cases l with
  | nil =>
    have nil : r 11 = 0#64 := chain
    rw [ite_eq_left nil]
    go_run
    refine Leads.mono ?_ fun _ => .inl
    go_return
    refine ⟨?_, trivial, free_same free (by region), bytes⟩
    rw [SoftFork.state_nil]
    rfl
  | cons h l =>
    have shown₂ := chain.1.shown
    have own₂ := chain.1.own
    have height := chain.1.height
    have low := chain.1.low
    have small := window.small.1
    rw [ite_eq_right chain.1.some]
    go_run
    rw [height_signed (by omega), ← BitVec.ofNat_add, height_signed (by omega),
      height_signed (by omega)]
    by_cases below : l.length + 1 < period
    · rw [ite_eq_left (lt_of_not_ge ((count_le (by omega) (by omega)).not.mpr (by omega)))]
      go_run
      refine Leads.mono ?_ fun _ => .inl
      go_return
      refine ⟨?_, trivial, free_same free (by region), bytes⟩
      rw [SoftFork.state_below on (by rwa [List.length_cons])]
      rfl
    have nonzero : BitVec.ofNat 64 period ≠ 0#64 := by
      have := window.some
      intro zero
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    rw [ite_eq_right (not_lt_of_ge ((count_le (by omega) (by omega)).mpr (by omega)))]
    go_run
    rw [ite_eq_right nonzero]
    go_run
    have below : (l.length + 1) % period < period := Nat.mod_lt _ (by omega)
    have left : BitVec.ofNat 64 l.length - BitVec.ofNat 64 ((l.length + 1) % period) =
        BitVec.ofNat 64 (l.length - (l.length + 1) % period) :=
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
    rw [remainder_word (by omega) (by omega) (by omega), left, height_signed (by omega),
      ite_eq_right (by
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
        omega)]
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    refine leads_lastPeriod votes now.world.still (l := h :: l)
      (t := l.length - (l.length + 1) % period) ?_ (by rw [List.length_cons]; omega)
      (by simp only [↓readPut]) fun u found kept => ?_
    · simpa only [↓readPut] using chain
    have found' : u 5 = back S (r 11) ((h :: l).length % period) := by
      rw [found, List.length_cons]
      simp only [↓readPut]
      congr 1
      omega
    go_run 198
    refine .done (.inr ⟨⟨on, by rw [List.length_cons]; omega⟩, rfl, 0#64, 0, 0#64, ?_⟩)
    dsimp only [periodSite]
    have store : Changes [(r 2 + 18446744073709551416#64, 200)] heap₂
      (storeLE 4 heap₂ (r 2 + 18446744073709551500#64) (BitVec.ofNat 64 period)) := by region
    have pool' := pool
    replace pool := pool.stores (fun s mem => now.able s (by
      rw [List.mem_singleton.mp mem]; simp)) store
    replace now := now.empty 0#64
    replace pool := pool.more (qs := [(0#64, 0)]) fun s _ => away_cons
      (fun _ _ other => absurd other (Nat.not_lt_zero _)) away_nil
    simp only [List.cons_append, List.nil_append] at pool
    refine ⟨⟨?_, ?_, ?_, ⟨jumps, votes, header, index, work, time⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ask.same (by region), free_same free (by region), ?_, ?_, ⟨by omega, by omega⟩,
      fun _ lt => absurd lt (Nat.not_lt_zero _), ?_, states.valid,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, ?_, ?_, ?_, ?_, ?_, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    all_goals try simp only [Nat.mul_zero, List.cons_append, List.nil_append]
    case refine_1 => go_state
    case refine_2 => exact pool.less (by region)
    case refine_3 => exact pool.fresh m
    all_goals try period_side
    case refine_7 => simp only [readMemory]; rfl
    case refine_10 =>
      simp only [readMemory]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    case refine_11 => exact owned_empty 8
    case refine_12 => exact fun s _ x hit => absurd hit (Nat.not_lt_zero _)
    case refine_13 =>
      exact libs.states.same states.map fun s mem x hit =>
        ((pool'.same (fun _ one => ⟨_, .head _, by
          rw [List.mem_singleton.mp one]; exact .refl⟩) store) s mem x
          hit).trans (bytes s mem x hit)
    case refine_14 =>
      rw [Nat.zero_mul]
      refine Eq.trans ?_ found'
      simp only [↓readPut]
      rw [found', List.length_cons]
      congr 1
      omega

end BtcLean.Impl.ISA.RV64.Chain
