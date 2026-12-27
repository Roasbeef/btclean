import BtcLean.Consensus.HeaderChain.Rule
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Busy
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Cover

/-!
  # The time warp and clock checks in Core on RV64

  The function compares the time of the first header of a period with the time of
  its parent, and the time of every header with the clock.

  Checked claims:
  * `leads_warp`: the function goes on exactly if the time warp rule holds.
  * `leads_clock`: the function goes on exactly if the time is at most two hours
    after a reading of the clock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word} {shows : Nat → Prop}

/-- The first header of a period is at most ten minutes older than its parent. -/
abbrev Fresh (P : HeaderChainParams) (n : Nat) (last x : BlockHeader) : Prop :=
  P.pow.enforceBip94 = true → n % P.pow.interval = 0 →
    last.time.toNat ≤ x.time.toNat + maxTimewarp

private theorem wide_time (t : UInt32) : t.toBitVec.setWidth 64 = BitVec.ofNat 64 t.toNat :=
  (BitVec.ofNat_toNat 64 t.toBitVec).symm

private theorem early_iff (x y : UInt32) :
    (x.toBitVec.setWidth 64).toInt < (y.toBitVec.setWidth 64 + 18446744073709551016#64).toInt ↔
      ¬y.toNat ≤ x.toNat + maxTimewarp := by
  have one := x.toNat_lt
  have two := y.toNat_lt
  have back : (BitVec.ofNat 64 y.toNat + 18446744073709551016#64).toInt = y.toNat - 600 := by
    rw [← BitVec.ofNat_add, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    split_ifs <;> omega
  rw [wide_time, wide_time, back, toInt_small (by omega), maxTimewarp]
  omega

set_option maxRecDepth 65536 in
/-- The third check. -/
theorem leads_warp (site : Site p H P a x last rest r m)
    (busy : Busy p lib cell a (rest.length + 1) r u heap) (u22 : u 22 = r 2 - 480#64)
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (later : Frozen p m heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 188#64, u, heap⟩ fun t =>
      Fresh P (rest.length + 1) last x ∧ Midway p lib H P cell a x last rest r m 230#64 t ∧
          t.regs 22 = r 2 - 480#64 ∧ t.regs 8 = BitVec.ofNat 64 x.time.toNat ∨
        ¬Fresh P (rest.length + 1) last x ∧ Midway p lib H P cell a x last rest r m 1238#64 t ∧
          t.regs 22 = r 2 - 480#64 := by
  have here := site.since (.changes changed (by simpa using site.stackTaken)) later
  have stack := site.stack
  have small := site.small
  have ⟨⟨shown, fixed⟩, _, _, _, time, _, _⟩ := site.header
  have pow := site.manager.params.pow
  have ⟨shown1, fixed1⟩ := pow.fields
  have first := pow.first
  have spacing := pow.spacing
  have timespan := pow.timespan
  have positive := pow.positive
  have whole := pow.whole
  have fits := pow.small
  have less : P.pow.interval ≤ P.pow.targetTimespan := Nat.div_le_self _ _
  have ⟨shown2, fixed2⟩ := site.branch.1.fields
  have time' := site.branch.1.time
  have one := x.time.toNat_lt
  have two := last.time.toNat_lt
  have frame := busy
  obtain ⟨⟨host, code, u2, u23, kept, _⟩, u9, u18, u19, u21, u24, height⟩ := busy
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 230
  simp only [flag_zero]
  refine leads_branch (fun off => ?_) fun on => ?_
  · refine .done (.inl ⟨fun on => absurd on (by simp [off]), ⟨rfl, frame.keeps
      (by dsimp only; rv_keeps), here, changed, later⟩, by rv_fact, by rv_fact; exact wide_time _⟩)
  · rv_run code' 230
    rw [quotient_small64 (by omega) (by omega) positive,
      show P.pow.targetTimespan / P.pow.targetSpacing = P.pow.interval from rfl,
      narrow_ofNat, signed_small small, remainder_small64 (by omega) (by omega)]
    have tiny := Nat.mod_le (rest.length + 1) P.pow.interval
    refine leads_branch (fun edge => ?_) fun inside => ?_
    · have edge := (ofNat_same (by omega) (by decide)).mp edge
      have on := Bool.eq_true_of_not_eq_false on
      rv_run code' 230 1238
      simp only [early_iff]
      refine leads_branch (fun bad => ?_) fun good => ?_
      · exact .done (.inr ⟨fun all => bad (all on edge), ⟨rfl, frame.keeps
          (by dsimp only; rv_keeps), here, changed, later⟩, by rv_fact⟩)
      · exact .done (.inl ⟨fun _ _ => Decidable.not_not.mp good, ⟨rfl, frame.keeps
          (by dsimp only; rv_keeps), here, changed, later⟩, by rv_fact, by
            rv_fact
            exact wide_time _⟩)
    · exact .done (.inl ⟨fun _ edge => absurd (by rw [edge]) inside, ⟨rfl, frame.keeps
        (by dsimp only; rv_keeps), here, changed, later⟩, by rv_fact, by
          rv_fact
          exact wide_time _⟩)

/-- The comparison in nanoseconds is one in seconds. -/
private theorem late_iff {ns : Nat} (small : ns + 2 ^ 43 ≤ 2 ^ 63) (y : UInt32) :
    (BitVec.ofNat 64 ns + 7200000000000#64).toInt <
        (BitVec.ofNat 64 y.toNat * 1000000000#64).toInt ↔
      ¬y.toNat ≤ ns / 10 ^ 9 + maxFutureBlockTime := by
  have := y.toNat_lt
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul, toInt_small (by omega), toInt_small (by omega),
    maxFutureBlockTime]
  omega

set_option maxRecDepth 65536 in
/-- The fourth check. -/
theorem leads_clock (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (busy : Busy p lib cell a (rest.length + 1) r u heap) (u22 : u 22 = r 2 - 480#64)
    (u8 : u 8 = BitVec.ofNat 64 x.time.toNat)
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (later : Later p m heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 230#64, u, heap⟩ fun t =>
      ∃ now, shows now ∧
        (futureTimeRule.Holds (now, x) ∧
            Midway p lib H P cell a x last rest r m 266#64 t ∧ t.regs 22 = r 2 - 480#64 ∨
          ¬futureTimeRule.Holds (now, x) ∧
            Midway p lib H P cell a x last rest r m 610#64 t ∧ t.regs 22 = r 2 - 480#64) := by
  have stack := site.stack
  obtain ⟨⟨host, code, u2, u23, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩, u9,
    u18, u19, u21, u24, height⟩ := busy
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have keep := host.keep
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  rv_call leads_now cover.clock with q out changes ⟨ns, ⟨small, reading⟩, q10⟩
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 266 610
  simp only [late_iff small]
  have changed : Changes [(r 2 - 17248#64, 17248)] m out := by region
  have here := site.since (.changes changed (by simpa using site.stackTaken)) later
  have frame : Busy p lib cell a (rest.length + 1) r q out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> rv_fact
    all_goals rv_fact
  refine leads_branch (fun bad => ?_) fun good => ?_
  · exact .done ⟨_, reading, .inr ⟨bad, ⟨rfl, frame.keeps (by dsimp only; rv_keeps), here, changed,
      later⟩, by rv_fact⟩⟩
  · have good : x.time.toNat ≤ ns / 10 ^ 9 + maxFutureBlockTime := Decidable.not_not.mp good
    exact .done ⟨_, reading, .inl ⟨good, ⟨rfl, frame.keeps (by dsimp only; rv_keeps), here,
      changed, later⟩, by rv_fact⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
