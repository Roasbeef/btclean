import BtcLean.Impl.ISA.RV64.Chain.Step.StepChains
import BtcLean.Impl.ISA.X86.Chain.Step.StepConnect
import BtcLean.Impl.ISA.X86.Chain.Step.StepFail
import BtcLean.Impl.ISA.X86.Chain.Step.StepFirst
import BtcLean.Impl.ISA.X86.Chain.Step.StepFork
import BtcLean.Impl.ISA.X86.Chain.Step.StepTail
import BtcLean.Impl.ISA.RV64.Chain.Step.Stepped

/-!
  # A step of Core's chain activation on x86-64

  Checked claims:
  * `leads_activateStep`: `Chainstate::ActivateBestChainStep` disconnects the blocks above the last
    common block of the active chain and the branch of the best candidate. Then it connects blocks
    of this branch. It stops when the new tip has more work than the old tip, at the end of the
    branch, or at a block that does not connect.

  The functions `ConnectTip` and `DisconnectTip` and the updates of other parts of the node are
  contracts in `StepCalls`. The theorem says nothing about a system error during a step.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs f t x y : Word} {a c k n total : Nat}
  {r u : Nat → Word} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {as bs : Branch} {S : StepPoint}

/-- The room that a step needs at most: some calls for each block of the active chain, for each
block of the branch, and at the end. -/
def stepRoom (c : Nat) (V : ChainView) (bs : Branch) : Nat :=
  c * (1 + V.active.length) + (3 * c + 1) * bs.length + 6 * c

/-- What the caller knows about the memory and the chain after the return. -/
private abbrev StepResult (p : Permissions) (H : Heap (UserData p)) (W : NodeRest H) (K : ChainPlace)
    (A : StepPlace) (fits : List Word → Word → Prop) (c : Nat) (r : Nat → Word) (m : Memory)
    (k : Nat) (V : ChainView) (R ts : List (Word × Nat)) (x y t : Word) (bs : Branch)
    (q : Nat → Word) (heap : Memory) : Prop :=
  q 7 = 1#64 ∧ ∃ S, StepDone p H W K A r m k V R ts x y S heap ∧ S.cost ≤ stepRoom c V bs ∧
    ∃ a n bad, Stepped K bs fits V t (readLE m (r 8) 1) a n bad S

/-- The program connects blocks, and then it returns. -/
private theorem step_climb (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (fork : bs.path[a - 1]? = some f) (old : t ∈ K.known)
    (room : ∃ j, H.room m (j + stepRoom c V bs))
    (state : Undoing p lib H W K A fs c r m k V R ts x y t a S u heap) (u8 : u 8 = f) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1168#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64ActivateStepBase, r, g, m, fs⟩ (stepRanges r K A V R ts)
        (StepResult p H W K A fits c r m k V R ts x y t bs)) := by
  have less : c * (1 + (V.active.length - a)) + (3 * c + 1) * (bs.length - a) + 6 * c ≤
      stepRoom c V bs := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_left _ (by omega))) _
  generalize whole : c * (1 + (V.active.length - a)) + (3 * c + 1) * (bs.length - a) = last at less
  have fine : last ≤ stepRoom c V bs := Nat.le_of_add_right_le less
  refine leads_stepFirst entry path fork state u8 fun q out q26 state =>
    leads_stepConnect entry path old room whole.le fine state q26 ?_ ?_
  · intro q out S b cap xs n e frame stage mode code advanced pos all
    refine leads_stepFail entry room (by omega) frame stage mode code pos all
      fun q out S' state calm flag => leads_stepTail entry room (by omega) state
        fun q fin S'' one done calm' flag' cost => ?_
    have known : ∀ d, some e = some d → d ∈ K.known := fun d same =>
      path.known d (List.mem_of_getElem? (advanced.failed d same).1)
    exact ⟨one, S'', done, by omega, a, n, _, ⟨path.common, (advanced.calm calm.1 calm.2 known).calm
      calm'.1 calm'.2 known, nofun, by simp [flag', flag]⟩⟩
  · intro q out S b cap xs n state goal
    refine leads_stepTail entry room (by omega) (state.toStepFrame.finish state.stage state.valid)
      fun q fin S' one done calm flag cost => ?_
    exact ⟨one, S', done, by omega, a, n, none, ⟨path.common, state.advanced.calm calm.1 calm.2
      nofun, fun _ => goal, by simp [flag, state.steady]⟩⟩

/-- `ActivateBestChainStep` moves the active chain along the branch `bs` of the best candidate.

The program disconnects the blocks above the last common block of the two chains. Then it connects
blocks of the branch until the new tip has more work than the old tip `t`, or it has connected all
of them, or a block fails. A failed block leads to the flag at A4, and the verdict is again that of
a valid block. The function returns one. -/
theorem leads_activateStep (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (chains : StepChains (user p) K A m V as bs) (last : V.active.getLast? = some t)
    (room : ∃ j, H.room m (j + stepRoom c V bs)) :
    Leads p lib ⟨coreAMD64ActivateStepBase, r, g, m, fs⟩
      (Handed H ⟨coreAMD64ActivateStepBase, r, g, m, fs⟩ (stepRanges r K A V R ts) fun q heap =>
        q 7 = 1#64 ∧ ∃ S, StepDone p H W K A r m k V R ts x y S heap ∧
          S.cost ≤ stepRoom c V bs ∧
            ∃ a n bad, Stepped K bs fits V t (readLE m (r 8) 1) a n bad S) := by
  have old : t ∈ K.known := chains.past t (chains.active ▸ List.mem_of_getLast? last)
  refine leads_stepFork entry last chains.new chains.tip fun u heap regs opened fork => ?_
  obtain ⟨a, path, at_, at_'⟩ := chains.path fork
  have one : c ≤ stepRoom c V bs := by unfold stepRoom; omega
  have many : c * (1 + (V.active.length - a)) ≤ stepRoom c V bs :=
    Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_le_mul_left c (by omega)))
  refine leads_stepPool entry regs opened (room_less room one) fun q out V' R' regs q8 calm here
    vars => ?_
  refine leads_stepDisconnect entry chains.old chains.active path.common.some at_' room many
    path.common.left (Nat.le_refl _) ⟨here, regs, ⟨_, vars⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, calm.2,
      ?_⟩ q8 fun q out S state q8 => step_climb entry path at_ old room state q8
  · rw [List.take_length]
    exact calm.1
  · rw [Nat.sub_self, Nat.add_zero, Nat.mul_one]

end BtcLean.Impl.ISA.X86.Chain
