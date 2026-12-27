import BtcLean.Impl.ISA.RV64.Chain.Step.StepFork
import BtcLean.Impl.ISA.X86.Chain.Active.FindFork
import BtcLean.Impl.ISA.X86.Chain.Step.StepHere

/-!
  # The start of a step of Core's chain activation on x86-64

  Checked claims:
  * `CallRegs.back`: the registers of the program after a call.
  * `leads_stepFork`: the program saves its registers and finds the last common block of the active
    chain and the branch of the best candidate.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs t x y : Word} {c k : Nat}
  {r u : Nat → Word} {f g : Flags} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {bs : Branch} {post : State → Prop}

private theorem tip_place (a e : Word) :
    a + (e - a) + 18446744073709551608#64 = e - 8#64 := by bv_decide

/-- The registers that keep their values during the step. The old tip is `t`. -/
def StepRegs (K : ChainPlace) (r : Nat → Word) (t : Word) (u : Nat → Word) : Prop :=
  u 4 = r 4 - 392#64 ∧ u 5 = K.state ∧ u 15 = t ∧ Forward u

/-- So do they during a call. The return address is on the stack. -/
def CallRegs (K : ChainPlace) (r : Nat → Word) (t : Word) (u : Nat → Word) : Prop :=
  u 4 = r 4 - 400#64 ∧ u 5 = K.state ∧ u 15 = t ∧ Forward u

/-- The registers after the return of a function. -/
theorem CallRegs.back {q : Nat → Word} (h : CallRegs K r t u) (top : q 4 = u 4 + 8#64)
    (kept : Keeps saved q u) (df : Forward q) : StepRegs K r t q := by
  obtain ⟨u4, u5, u15, _⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, df⟩

/-- The arguments in the frame: the verdict, the best candidate, the list of new blocks, and the
addresses of the pointers to the block and of the flag for a failed block. -/
def StepSlots (A : StepPlace) (r : Nat → Word) (heap : Memory) : Prop :=
  readLE heap (r 4 - 376#64) 8 = A.most ∧ readLE heap (r 4 - 360#64) 8 = A.verdict ∧
    readLE heap (r 4 - 352#64) 8 = A.trace ∧ readLE heap (r 4 - 328#64) 8 = r 1 ∧
      readLE heap (r 4 - 304#64) 8 = r 8

/-- The ranges of the prologue. -/
abbrev openParts (r : Nat → Word) : List (Word × Nat) :=
  [slotPart r, (r 4 - 136#64, 136), stepStack r]

/-- The state behind the prologue. Two variables have the address of the list in the pool. -/
def Opened (p : Permissions) (lib : Library) (A : StepPlace) (fs : Word) (r : Nat → Word)
    (m heap : Memory) : Prop :=
  StepSaved p lib fs r m heap ∧ Later (user p) m heap ∧ Changes (openParts r) m heap ∧
    StepSlots A r heap ∧ readLE heap (r 4 - 392#64) 8 = r 4 - 232#64 ∧
      readLE heap (r 4 - 384#64) 8 = r 4 - 232#64

set_option maxRecDepth 65536 in
/-- The prologue. -/
private theorem fork_prologue (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (last : V.active.getLast? = some t)
    (next : ∀ u g heap, CallRegs K r t u → readLE heap (r 4 - 400#64) 8 = 4307721#64 →
      u 7 = K.state + 88#64 → u 6 = A.most →
        Opened p lib A fs r m heap → Leads p lib ⟨coreAMD64FindForkBase, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase, r, f, m, fs⟩ post := by
  have ⟨host, code, act, text, cover, calls, link, top, df, stack, state, verdict, most, trace,
    pool, node, few, reason, given, pair, _, found, extra, own, off, limits, threads⟩ := entry
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have here := node.chain
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
  have first := here.first
  have clear : Apart (r 4 - 1048968#64, 1048976) (K.state + 72#64, 32) := here.below.1
  have clearArray : Apart (r 4 - 1048968#64, 1048976) (V.array, 8 * V.active.length) :=
    here.below.2.1
  obtain ⟨e, ending, some, shownTip, tipHere, tipGap⟩ := here.tip last
  have shownTip : Shown (reads p) 8 (e - 8#64, 8) := shownTip
  have code' := act .activateStep
  have later : Frozen (user p) m m := fun _ _ => rfl
  x_run code' 99 1888
  rw [ite_eq_right some.symm]
  x_run code'
  refine leads_pause (known := fun heap => readLE heap (r 4 - 400#64) 8 = 4307721#64 ∧
    Opened p lib A fs r m heap) ⟨by x_fact, ?_, ‹Frozen (user p) m _›, by region, ?_,
      by x_fact; rfl, by x_fact; rfl⟩
      fun heap ⟨ret, known⟩ => next _ _ heap ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret
        (by x_fact) (by x_fact) known
  · exact ⟨host, ‹_›, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact⟩
  · exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩

/-- The search for the last common block. -/
private theorem fork_search (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (last : V.active.getLast? = some t) (branch : BranchAt (user p) bs m) (tip : A.most = bs.tip)
    (regs : CallRegs K r t u) (ret : readLE heap (r 4 - 400#64) 8 = 4307721#64)
    (u7 : u 7 = K.state + 88#64)
    (u6 : u 6 = A.most) (opened : Opened p lib A fs r m heap)
    (next : ∀ u g heap, StepRegs K r t u → Opened p lib A fs r m heap →
      ForkOf bs V.active (u 0) →
        Leads p lib ⟨coreAMD64ActivateStepBase + 121#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64FindForkBase, u, g, heap, fs⟩ post := by
  have ⟨u4, _, _, df⟩ := regs
  obtain ⟨saved, later, stores, ⟨most, verdict, trace, given, flag⟩, one, two⟩ := opened
  have here := entry.node.chain
  have stack := entry.stack
  have clear : Apart (r 4 - 1048968#64, 1048976) (K.state + 72#64, 32) := here.below.1
  have clearArray : Apart (r 4 - 1048968#64, 1048976) (V.array, 8 * V.active.length) :=
    here.below.2.1
  have ⟨host, code, _⟩ := saved
  have away {q : Word × Nat} (gap : Apart (stepWhole r) q) :
      ∀ s ∈ openParts r, Apart s q := List.forall_mem_cons.mpr
    ⟨gap.mono (by region), List.forall_mem_cons.mpr ⟨gap.mono (by region),
      List.forall_mem_singleton.mpr (gap.mono (by region))⟩⟩
  have fields : Copy m heap (K.state + 72#64) (K.state + 72#64) 32 :=
    changes_copy stores (away clear)
  have vector : Part (K.state + 88#64, 16) (K.state + 72#64, 32) := by region
  have chain := here.vector.copied (copy_part fields vector)
    (changes_copy stores (away clearArray))
  have some : V.active ≠ [] := fun none => by simp [none] at last
  have low : Part (u 4 - 72#64, 72) (r 4 - 1048968#64, 1048976) := by
    rw [u4]
    region
  replace branch : BranchAt (user p) bs heap := branch.frozen later
  rw [← u7] at chain vector
  refine leads_after (leads_findFork host code.chain code.header (callee_link u4 ret) df
    (by rw [u4]; region) (by rw [u4]; region) chain ((clear.mono low).mono_right vector)
      (clearArray.mono low) some branch (u6.trans tip)) host.keep
        fun q g out q4 kept df' step fork same => ?_
  rw [u4, ret]
  have frame : ∀ s ∈ [(u 4 - 72#64, 72)], Apart s (r 4 - 392#64, 400) := by
    rw [u4]
    exact List.forall_mem_singleton.mpr (by region)
  have copy : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 400 := changes_copy step frame
  have changes : Changes [stepStack r] heap out := by
    refine step.parts ?_
    rw [u4]
    exact List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  refine next q g out (regs.back q4 kept df') ⟨saved.copied same
    (copy_part (q := savedPart r) (s := (r 4 - 392#64, 400)) copy (by region)),
      later.frozen same, ?_, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact,
        by x_fact⟩ fork
  exact stores.trans (changes.mono (by simp))

/-- The start of the function. The program finds the last common block. -/
theorem leads_stepFork (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (last : V.active.getLast? = some t) (branch : BranchAt (user p) bs m) (tip : A.most = bs.tip)
    (next : ∀ u g heap, StepRegs K r t u → Opened p lib A fs r m heap →
      ForkOf bs V.active (u 0) →
        Leads p lib ⟨coreAMD64ActivateStepBase + 121#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase, r, f, m, fs⟩ post :=
  fork_prologue entry last fun _ _ _ regs ret u7 u6 opened =>
    fork_search entry last branch tip regs ret u7 u6 opened next

end BtcLean.Impl.ISA.X86.Chain
