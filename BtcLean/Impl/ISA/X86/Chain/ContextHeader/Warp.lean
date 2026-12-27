import BtcLean.Consensus.HeaderChain.Rule
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Warp
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Busy
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.Numbers
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The time warp and clock checks in Core on x86-64

  The function compares the time of the first header of a period with the time of
  its parent, and the time of every header with the clock.

  Checked claims:
  * `leads_warp`: the function goes on exactly if the time warp rule holds.
  * `leads_clock`: the function goes on exactly if the time is at most two hours
    after a reading of the clock.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Branch)
open BtcLean.Impl.ISA.RV64.Chain.ContextHeader (Fresh)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word} {g : Flags} {shows : Nat → Prop}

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
    (busy : Busy p fs a (rest.length + 1) r m u heap)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (later : Frozen (user p) m heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 272#64, u, g, heap, fs⟩ fun t =>
      Fresh P (rest.length + 1) last x ∧ Midway p fs H P a x last rest r m 353#64 t ∨
        ¬Fresh P (rest.length + 1) last x ∧ Midway p fs H P a x last rest r m 1737#64 t := by
  have here := site.since changed later
  have stack := site.stack
  have small := site.small
  have ⟨object, _, _, _, time, _, _⟩ := site.header
  have ⟨shown, fixed⟩ := object.user
  have pow := site.manager.params.pow
  have ⟨shown1, fixed1⟩ := pow.fields.user
  have first := pow.first
  have spacing := pow.spacing
  have timespan := pow.timespan
  have positive := pow.positive
  have whole := pow.whole
  have fits := pow.small
  have less : P.pow.interval ≤ P.pow.targetTimespan := Nat.div_le_self _ _
  have within : P.pow.targetSpacing ≤ P.pow.targetTimespan := whole
  have ⟨shown2, fixed2⟩ := site.branch.1.fields.user
  have time' := site.branch.1.time
  have one := x.time.toNat_lt
  have two := last.time.toNat_lt
  have quotient : (BitVec.ofNat 64 P.pow.targetTimespan).sdiv (BitVec.ofNat 64
      P.pow.targetSpacing) = BitVec.ofNat 64 P.pow.interval := sdiv_small (by omega) (by omega)
  have ⟨spacingSome, spacingExact⟩ := division_some (b := P.pow.targetSpacing) (by omega) positive
  have ⟨leadSome, leadExact⟩ := division_some (b := P.pow.interval) (by omega)
    (Nat.div_pos whole positive)
  have remainder : (((BitVec.ofNat 64 (rest.length + 1)).setWidth 32).signExtend 64).srem
      (BitVec.ofNat 64 P.pow.interval) =
        BitVec.ofNat 64 ((rest.length + 1) % P.pow.interval) := by
    rw [narrow_ofNat, signed_small small]
    exact srem_small (by omega) (by omega)
  have frame := busy
  obtain ⟨⟨code, u4, u5, df, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩ := busy
  have code' := code.header .contextualCheckBlockHeader
  x_run code' 353
  simp only [flag_test]
  refine leads_branch (fun off => ?_) fun on => ?_
  · refine .done (.inl ⟨fun on => absurd on (by simp [off]), rfl, rfl, frame.keeps
      (by dsimp only; x_keeps) (by x_fact), here, changed, later⟩)
  · x_run code' 353
    rotate_left
    · exact .inr (by simpa only [quotient] using leadExact)
    · simpa only [quotient] using leadSome
    simp only [quotient, remainder]
    have tiny := Nat.mod_le (rest.length + 1) P.pow.interval
    refine leads_branch (fun edge => ?_) fun inside => ?_
    · have edge := (ofNat_same (by omega) (by decide)).mp edge
      have on := Bool.eq_true_of_not_eq_false on
      x_run code' 353 1737
      simp only [early_iff]
      refine leads_branch (fun bad => ?_) fun good => ?_
      · exact .done (.inr ⟨fun all => bad (all on edge), rfl, rfl, frame.keeps
          (by dsimp only; x_keeps) (by x_fact), here, changed, later⟩)
      · exact .done (.inl ⟨fun _ _ => Decidable.not_not.mp good, rfl, rfl, frame.keeps
          (by dsimp only; x_keeps) (by x_fact), here, changed, later⟩)
    · exact .done (.inl ⟨fun _ edge => absurd (by rw [edge]) inside, rfl, rfl, frame.keeps
        (by dsimp only; x_keeps) (by x_fact), here, changed, later⟩)

/-- The comparison in nanoseconds is one in seconds. -/
private theorem late_iff {ns : Nat} (small : ns + 2 ^ 43 ≤ 2 ^ 63) (y : UInt32) :
    (BitVec.ofNat 64 ns + 7200000000000#64).toInt <
        (y.toBitVec.setWidth 64 * 1000000000#64).toInt ↔
      ¬y.toNat ≤ ns / 10 ^ 9 + maxFutureBlockTime := by
  have := y.toNat_lt
  rw [wide_time, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, toInt_small (by omega),
    toInt_small (by omega), maxFutureBlockTime]
  omega

set_option maxRecDepth 65536 in
/-- The fourth check. -/
theorem leads_clock (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (busy : Busy p fs a (rest.length + 1) r m u heap)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (later : Frozen (user p) m heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 353#64, u, g, heap, fs⟩ fun t =>
      ∃ now, shows now ∧
        (futureTimeRule.Holds (now, x) ∧ Midway p fs H P a x last rest r m 391#64 t ∨
          ¬futureTimeRule.Holds (now, x) ∧ Midway p fs H P a x last rest r m 784#64 t) := by
  have stack := site.stack
  have link' := site.link
  have ⟨object, _, _, _, time, _, _⟩ := site.header
  have ⟨shown, fixed⟩ := object.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨code, u4, u5, df, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩ := busy
  have code' := code.header .contextualCheckBlockHeader
  x_run code'
  x_call leads_now cover.clock with q out changes ⟨ns, ⟨small, reading⟩, q0⟩
  have code' := code.header .contextualCheckBlockHeader
  x_run code' 391 784
  simp only [late_iff small]
  have changed : Changes [(r 4 - 17208#64, 17208)] m out := by region
  have here := site.since changed later
  have frame : Busy p fs a (rest.length + 1) r m q out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> x_fact
    all_goals x_fact
  refine leads_branch (fun bad => ?_) fun good => ?_
  · exact .done ⟨_, reading, .inr ⟨bad, rfl, rfl, frame.keeps (by dsimp only; x_keeps)
      (by x_fact), here, changed, later⟩⟩
  · have good : x.time.toNat ≤ ns / 10 ^ 9 + maxFutureBlockTime := Decidable.not_not.mp good
    exact .done ⟨_, reading, .inl ⟨good, rfl, rfl, frame.keeps (by dsimp only; x_keeps)
      (by x_fact), here, changed, later⟩⟩

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
