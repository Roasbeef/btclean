import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.WindowAt

/-!
  # The answers of btcd's deploymentChecker on RV64

  The function `thresholdStateTransition` asks about a soft fork through an interface.
  The methods of this file read the parameters of the fork and one block.

  Checked claims:
  * `leads_signals`: `Condition` says if a block votes for the fork.
  * `leads_eligible`: `EligibleToActivate` compares the next height with the lowest one.
  * `leads_speedy`: `IsSpeedy` looks at the two special fields.
  * `leads_votes`: `RuleChangeActivationThreshold` returns the number of votes.
  * `leads_window`: `MinerConfirmationWindow` returns the length of a period.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d b : Word} {F : SoftFork}
  {h : BlockHeader} {n period threshold : Nat}

/-- The word of a small number is zero only for the number zero. -/
theorem word_zero (small : n < 2 ^ 64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl
    rfl

/-- The height of the next block as a 32-bit number. -/
theorem next_word (low : n + 1 < 2 ^ 31) :
    ((BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) + 1#64) <<< 32 >>> 32).toNat =
      n + 1 := by
  rw [height_signed (by omega)]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A 32-bit number stays the same if the code clears the upper half. -/
theorem half_value (small : n < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 32 >>> 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

/-- The three highest bits of the version. -/
theorem top_word (v : UInt32) :
    3758096384#64 &&& BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat)) =
      536870912#64 ↔ v &&& Bip9Deployment.topMask = Bip9Deployment.topBits := by
  have : BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat) = v.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [this, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, Bip9Deployment.topMask,
    Bip9Deployment.topBits]
  generalize v.toBitVec = w
  change _ ↔ w &&& 0xe0000000#32 = 0x20000000#32
  bv_decide

/-- The bit of the fork in the version. -/
theorem vote_word (v : UInt32) (few : n < 32) :
    0 < ((BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat)) &&&
      (1#64 <<< BitVec.toNat (BitVec.ofNat 64 n &&& 63#64) &&&
        0#64 - if (BitVec.ofNat 64 n).toNat < 64 then 1#64 else 0#64)) <<< 32 >>> 32).toNat ↔
      v &&& (1 <<< n.toUInt32) ≠ 0 := by
  have : BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat) = v.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  have mask : (1 <<< n.toUInt32 : UInt32).toBitVec = 1#32 <<< n := by
    interval_cases n <;> rfl
  have mask' : 1#64 <<< BitVec.toNat (BitVec.ofNat 64 n &&& 63#64) &&& 0#64 - 1#64 =
      (1#32 <<< n).setWidth 64 := by
    interval_cases n <;> decide
  have pos (x : Word) : 0 < x.toNat ↔ x ≠ 0#64 := by
    rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, ← BitVec.toNat_inj]
    rfl
  rw [this, ite_eq_left (by rw [BitVec.toNat_ofNat]; omega), mask', pos, ne_eq, ne_eq,
    ← UInt32.toBitVec_inj, UInt32.toBitVec_and, mask]
  generalize v.toBitVec = w
  generalize 1#32 <<< n = t
  change _ ↔ ¬w &&& t = 0#32
  bv_decide

set_option maxRecDepth 65536 in
/-- `MinerConfirmationWindow` returns the length of a period. -/
theorem leads_window (code : Linked G.p BtcdDeploymentRV64.image m)
    (ready : Ready G S r m [] [(r 10, 16)] (G.deep + 8) 0) (ask : CheckerAt G m (r 10) d b)
    (window : WindowAt G S b period threshold) :
    Leads G.p G.lib ⟨btcdRV64PointerWindowBase, r, m⟩
      (Returned G ⟨btcdRV64PointerWindowBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 period) := by
  obtain ⟨some, shown, -, chain⟩ := ask
  have shown₁ := window.shown
  have own₁ := window.own
  have shown₂ := window.shown'
  have own₂ := window.own'
  have value := window.blocks
  go_start 8
  go_run
  rw [ite_eq_right some]
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- `RuleChangeActivationThreshold` returns the number of votes that the fork needs. -/
theorem leads_votes (code : Linked G.p BtcdDeploymentRV64.image m)
    (ready : Ready G S r m [] [(r 10, 16)] (G.deep + 8) 0) (ask : CheckerAt G m (r 10) d b)
    (window : WindowAt G S b period threshold) (fork : ForkAt G S d b F) :
    Leads G.p G.lib ⟨btcdRV64PointerThresholdBase, r, m⟩
      (Returned G ⟨btcdRV64PointerThresholdBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 (F.checker period threshold).threshold) := by
  obtain ⟨some, shown, parameters, chain⟩ := ask
  have shown₁ := window.shown
  have own₁ := window.own
  have shown₂ := window.shown'
  have own₂ := window.own'
  have value := window.votes
  have shown₃ := fork.shown
  have own₃ := fork.own
  have votes := fork.votes
  have small := fork.small
  change Leads _ _ _ (Returned _ _ _ _ fun q _ =>
    q 10 = BitVec.ofNat 64 (if F.votes = 0 then threshold else F.votes))
  go_start 8
  go_run
  rw [ite_eq_right some]
  go_run
  refine leads_branch (fun none => ?_) fun own => ?_
  · go_run
    go_return
    rw [ite_eq_left ((word_zero (by omega)).mp none)]
  · go_run
    go_return
    rw [ite_eq_right ((word_zero (by omega)).not.mp own)]

set_option maxRecDepth 65536 in
/-- `IsSpeedy` says if the fork has a lowest height or its own number of votes. -/
theorem leads_speedy (code : Linked G.p BtcdDeploymentRV64.image m)
    (ready : Ready G S r m [] [(r 10, 16)] (G.deep + 8) 0) (ask : CheckerAt G m (r 10) d b)
    (fork : ForkAt G S d b F) :
    Leads G.p G.lib ⟨btcdRV64PointerSpeedyBase, r, m⟩
      (Returned G ⟨btcdRV64PointerSpeedyBase, r, m⟩ [] 0 fun q _ =>
        q 10 = if F.speedy then 1#64 else 0#64) := by
  obtain ⟨some, shown, parameters, -⟩ := ask
  have shown₃ := fork.shown
  have own₃ := fork.own
  have votes := fork.votes
  have lowest := fork.lowest
  have small := fork.small
  go_start 8
  go_run
  rw [ite_eq_right some]
  go_run
  refine leads_branch (fun none => ?_) fun own => ?_
  · go_run
    go_return
    rw [SoftFork.speedy, (word_zero (by omega)).mp none, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [decide_eq_true_iff, Nat.pos_iff_ne_zero]
    exact ⟨.inr, fun either => either.resolve_left fun no => no rfl⟩
  · go_run
    go_return
    have : F.speedy = true := decide_eq_true (.inl ((word_zero (by omega)).not.mp own))
    rw [this]
    rfl

set_option maxRecDepth 65536 in
/-- `EligibleToActivate` compares the height of the next block with the lowest height. -/
theorem leads_eligible (code : Linked G.p BtcdDeploymentRV64.image m)
    (ready : Ready G S r m [] [(r 10, 16)] (G.deep + 8) 0) (ask : CheckerAt G m (r 10) d b)
    (fork : ForkAt G S d b F) (node : NodeAt G S (r 11) h n) :
    Leads G.p G.lib ⟨btcdRV64PointerEligibleBase, r, m⟩
      (Returned G ⟨btcdRV64PointerEligibleBase, r, m⟩ [] 0 fun q _ =>
        q 10 = if F.lowest ≤ n + 1 then 1#64 else 0#64) := by
  obtain ⟨some, shown, parameters, -⟩ := ask
  have shown₃ := fork.shown
  have own₃ := fork.own
  have lowest := fork.lowest
  have small := fork.small
  have shown₄ := node.shown
  have own₄ := node.own
  have height := node.height
  have low := node.low
  go_start 8
  go_run
  rw [ite_eq_right some]
  go_run
  refine leads_branch (fun none => ?_) fun own => ?_
  · go_run
    go_return
    rw [ite_eq_left (by have := (word_zero (by omega)).mp none; omega)]
  · go_run
    go_return
    rw [next_word low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases le : F.lowest ≤ n + 1
    · rw [ite_eq_left le, ite_eq_right (show ¬n + 1 < F.lowest by omega)]
      rfl
    · rw [ite_eq_right le, ite_eq_left (show n + 1 < F.lowest by omega)]
      rfl

set_option maxRecDepth 65536 in
/-- `Condition` says if the block at X11 votes for the fork. -/
theorem leads_signals (code : Linked G.p BtcdDeploymentRV64.image m)
    (ready : Ready G S r m [] [(r 10, 16)] (G.deep + 8) 0) (ask : CheckerAt G m (r 10) d b)
    (fork : ForkAt G S d b F) (node : NodeAt G S (r 11) h n) :
    Leads G.p G.lib ⟨btcdRV64PointerSignalsBase, r, m⟩
      (Returned G ⟨btcdRV64PointerSignalsBase, r, m⟩ [] 0 fun q _ =>
        q 10 = (if (F.checker period threshold).condition h then 1#64 else 0#64) ∧
          q 11 = 0#64) := by
  obtain ⟨some, shown, parameters, -⟩ := ask
  have shown₃ := fork.shown
  have own₃ := fork.own
  have bit := fork.bit
  have few := fork.few
  have shown₄ := node.shown
  have own₄ := node.own
  have version := node.version
  go_start 8
  go_run
  rw [ite_eq_right some]
  go_run
  refine leads_branch (fun none => ?_) fun own => ?_
  · go_run
    go_return
    refine ⟨ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl, trivial⟩
    change _ ↔ Bip9Deployment.signals _ h = true
    rw [vote_word _ few, Bip9Deployment.signals_iff]
    exact ⟨fun vote => ⟨(top_word _).mp none, vote⟩, And.right⟩
  · go_run
    go_return
    refine ⟨(ite_eq_right fun vote => own ((top_word _).mpr ?_)).symm, trivial⟩
    exact ((Bip9Deployment.signals_iff _ h).mp vote).1

end BtcLean.Impl.ISA.RV64.Chain
