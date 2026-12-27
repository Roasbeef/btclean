import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.RV64.Chain.Active.FindFork
import BtcLean.Impl.ISA.RV64.Chain.Step.StepHere

/-!
  # The fork point in a step of Core's chain activation on RV64

  Checked claims:
  * `leads_stepFork`: the program saves the registers and finds the last common block of the active
    chain and the branch of the best candidate.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell t x y : Word} {c k : Nat}
  {r : Nat → Word} {m : Memory} {V : ChainView} {R ts : List (Word × Nat)} {bs : Branch}
  {post : State → Prop}

/-- The `Chainstate` has the active chain. -/
theorem SelectionAt.vector {ok : Word → Prop} {H : Heap ok} {Q : Word × Nat}
    (h : SelectionAt p H Q K V m) :
    ChainAt p (K.state + 88#64) V.array V.active m := by
  have fields := h.fields
  have last := h.last
  exact ⟨by region, h.first, by rv_fact, h.short, h.array, h.items⟩

private theorem tip_place (a e : Word) :
    a + (e - a) + 18446744073709551608#64 = e - 8#64 := by bv_decide

/-- The registers before the program sets the address of the pool. -/
def OpenRegs (K : ChainPlace) (A : StepPlace) (r : Nat → Word) (t : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 432#64 ∧ u 9 = K.state ∧ u 21 = A.verdict ∧ u 22 = A.most ∧ u 24 = A.trace ∧
    u 25 = t ∧ Keeps [3, 4] u r

/-- The state behind the prologue. -/
def Opened (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (heap : Memory) : Prop :=
  SelectSaved p lib cell r heap ∧ Later p m heap ∧
    Changes [slotPart r, highPart r, stepStack r] m heap ∧
    readLE heap (r 2 - 400#64) 8 = r 13 ∧ readLE heap (r 2 - 360#64) 8 = r 14

set_option maxRecDepth 65536 in
/-- The prologue. -/
private theorem fork_prologue (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (last : V.active.getLast? = some t)
    (next : ∀ u heap, OpenRegs K A r t u → u 1 = coreRV64ActivateStepBase + 86#64 →
      u 10 = K.state + 88#64 → u 11 = A.most → Opened p lib cell r m heap →
        Leads p lib ⟨coreRV64FindForkBase, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase, r, m⟩ post := by
  have ⟨host, code, act, text, cover, calls, link, stack, state, verdict, most, trace, pool, node,
    _, reason, given, pair, _, found, extra, own, off, one, threads⟩ := entry
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have here := node.chain
  have fields := here.fields
  have first := here.first
  have clear : Apart (r 2 - 1049008#64, 1049008) (K.state + 72#64, 32) := here.below.1
  have clearArray : Apart (r 2 - 1049008#64, 1049008) (V.array, 8 * V.active.length) :=
    here.below.2.1
  obtain ⟨e, ending, some, shownTip, tipHere, tipGap⟩ := here.tip last
  rw [← tip_place V.array e] at shownTip tipHere tipGap
  have code' := act .activateStep
  have later : Later p m m := .refl
  rv_run code' 86
  rw [ite_eq_right some.symm]
  rv_run code' 86
  refine leads_pause (known := Opened p lib cell r m) ⟨?_, ‹_›, ?_, ?_, ?_⟩ fun heap known =>
    next _ heap ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩ (by rv_fact; rfl) (by rv_fact) (by rv_fact) known
  · exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact,
      by rv_fact⟩
  · region
  · rv_fact
  · rv_fact

/-- The search for the last common block. -/
private theorem fork_search {u : Nat → Word} {heap : Memory}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (last : V.active.getLast? = some t) (branch : BranchAt p bs m) (tip : A.most = bs.tip)
    (regs : OpenRegs K A r t u) (u1 : u 1 = coreRV64ActivateStepBase + 86#64)
    (u10 : u 10 = K.state + 88#64) (u11 : u 11 = A.most) (opened : Opened p lib cell r m heap)
    (next : ∀ u heap, OpenRegs K A r t u → Opened p lib cell r m heap →
      ForkOf bs V.active (u 10) →
        Leads p lib ⟨coreRV64ActivateStepBase + 86#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64FindForkBase, u, heap⟩ post := by
  obtain ⟨saved, later, stores, slot20, slot48⟩ := opened
  obtain ⟨u2, u9, u21, u22, u24, u25, kept⟩ := regs
  have here := entry.node.chain
  have stack := entry.stack
  have clear : Apart (r 2 - 1049008#64, 1049008) (K.state + 72#64, 32) := here.below.1
  have clearArray : Apart (r 2 - 1049008#64, 1049008) (V.array, 8 * V.active.length) :=
    here.below.2.1
  have ⟨host, code, _⟩ := saved
  have away {q : Word × Nat} (gap : Apart (stepWhole r) q) :
      ∀ s ∈ [slotPart r, highPart r, stepStack r], Apart s q := List.forall_mem_cons.mpr
    ⟨gap.mono (by region), List.forall_mem_cons.mpr ⟨gap.mono (by region),
      List.forall_mem_singleton.mpr (gap.mono (by region))⟩⟩
  have fields : Copy m heap (K.state + 72#64) (K.state + 72#64) 32 :=
    changes_copy stores (away clear)
  have vector : Part (K.state + 88#64, 16) (K.state + 72#64, 32) := by region
  have chain := here.vector.copied (copy_part fields vector)
    (changes_copy stores (away clearArray))
  have some : V.active ≠ [] := fun none => by simp [none] at last
  have low : Part (u 2 - 80#64, 80) (r 2 - 1049008#64, 1049008) := by
    rw [u2]
    region
  replace branch : BranchAt p bs heap := branch.frozen later
  rw [← u10] at chain vector
  refine leads_after (leads_findFork host code.chain code.header (by rw [u1]; decide)
    (by rw [u2]; region) chain ((clear.mono low).mono_right vector) (clearArray.mono low) some
      branch (u11.trans tip)) host.keep fun q out q2 saves step fork same => ?_
  rw [u1]
  have frame : ∀ s ∈ [(u 2 - 80#64, 80)], Apart s (r 2 - 432#64, 432) := by
    rw [u2]
    exact List.forall_mem_singleton.mpr (by region)
  have copy : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 432 := changes_copy step frame
  have changes : Changes [stepStack r] heap out := by
    refine step.parts ?_
    rw [u2]
    exact List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  refine next q out ⟨q2.trans u2, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩ ⟨saved.copied same (copy_part (q := (r 2 - 120#64, 120))
      (s := (r 2 - 432#64, 432)) copy (by region)), later.frozen same, ?_,
      by rv_fact, by rv_fact⟩ fork
  exact stores.trans (changes.mono (by simp))

/-- The start of the function. The program finds the last common block. -/
theorem leads_stepFork (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (last : V.active.getLast? = some t) (branch : BranchAt p bs m) (tip : A.most = bs.tip)
    (next : ∀ u heap, OpenRegs K A r t u → Opened p lib cell r m heap →
      ForkOf bs V.active (u 10) →
        Leads p lib ⟨coreRV64ActivateStepBase + 86#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase, r, m⟩ post :=
  fork_prologue entry last fun _ _ regs u1 u10 u11 opened =>
    fork_search entry last branch tip regs u1 u10 u11 opened next

end BtcLean.Impl.ISA.RV64.Chain
