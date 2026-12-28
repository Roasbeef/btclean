import BtcLean.Impl.ISA.X86.Chain.Model.Program
import BtcLean.Impl.ISA.X86.Chain.ThresholdStep

/-!
  # A simple `thresholdStateTransition`

  The function reads the height of the node and returns the next state of one soft fork for
  one chain.

  Checked claims:
  * `thresholdStep_serves`: such a function meets the assumption about
    `thresholdStateTransition`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (IndexView)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BlockRules Go Wide

/-- The state with the number in a byte. -/
def stateOf (b : BitVec 8) : ThresholdState :=
  if b = 0#8 then .defined else
    if b = 1#8 then .started else
      if b = 2#8 then .lockedIn else
        if b = 3#8 then .active else .failed

/-- The byte with the number of a state has this state. -/
theorem stateOf_code (s : ThresholdState) : stateOf (BitVec.ofNat 8 (stateCode s)) = s := by
  cases s <;> rfl

/-- Return the state behind the block at the node in RBX without an error. -/
def stepAnswer (F : SoftFork) (period threshold : Nat) (l : List BlockHeader) (s : State) :
    State :=
  let height := (readLE s.mem (s.regs 3 + 56#64) 4).toNat
  back s (fun k => if k = 0 then BitVec.ofNat 64 (stateCode (deploymentStep
      (F.checker period threshold) F.speedy (stateOf ((s.regs 0).setWidth 8))
      (l.drop (l.length - (height + 1))) (height + 1))) else
    if k = 3 then 0#64 else s.regs k) s.mem

variable {serve : Word → State → State} {V : IndexView} {T : Hash256 → List BlockHeader}
  {f : List (BitVec 8) → Word} {n : Nat} {F : SoftFork} {i : Word} {period threshold : Nat}
  {l : List BlockHeader}

/-- A function with this answer meets the assumption. -/
theorem thresholdStep_serves
    (at_ : serve 0x7bf8c0#64 = stepAnswer F period threshold l) :
    ThresholdStep (program serve) V T f n F i period threshold l where
  step S r g m fs d b s h y older _ _ _ _ _ _ _ suffix call state ready _ := by
    have node := call.chain.1
    have height : (readLE m (r 3 + 56#64) 4).toNat = older.length + 1 := by
      have low := node.low
      have part : Part (r 3 + 56#64, 4) (r 3, 112) := by region
      have same : readLE m (r 3 + 56#64) 4 = readLE S.start (r 3 + 56#64) 4 :=
        read_agree fun x hit => ready.world.still x (node.own x (part x hit))
      rw [same, node.height, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by rw [List.length_cons] at low ⊢; omega)
    have cut : l.drop (l.length - (older.length + 1 + 1)) = h :: y :: older := by
      obtain ⟨front, rfl⟩ := suffix
      rw [List.length_append, List.length_cons, List.length_cons, Nat.add_sub_cancel,
        List.drop_left]
    refine leads_back at_ rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    refine ⟨?_, rfl, call.free⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true, state, stateOf_code, height, cut]
    cases deploymentStep (F.checker period threshold) F.speedy s (h :: y :: older)
      (older.length + 1 + 1) <;> rfl

end BtcLean.Impl.ISA.X86.Chain.Model
