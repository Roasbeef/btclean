import BtcLean.Impl.ISA.RV64.Chain.Step.Advanced
import BtcLean.Impl.ISA.X86.Chain.Step.StepCalls
import BtcLean.Impl.ISA.X86.Chain.Step.StepFrame

/-!
  # The state while a step of Core's chain activation connects blocks on x86-64

  The program lists some entries of the branch in a vector, and then it connects their blocks.

  Checked claims:
  * `Climbing.renew`: the state after a change of the vector.
  * `Climbing.vary`: the state survives new values of some variables.
  * `Climbing.called`: the state after the call of a function that needs only the stack.
  * `Climbing.clear`: the state after the program has emptied the vector.
  * `Climbing.push`: the state after the store of one more entry.
  * `Climbing.quiet`: the state survives a function of the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The active chain has the first `n` entries of the branch `bs`. The old tip is `t`. The vector
has the entries `xs` and room for `cap` entries in the block at `b`. -/
structure Climbing (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (S : StepPoint) (u : Nat → Word) (heap : Memory) : Prop extends
    StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap where
  /-- The node has the pool. -/
  stage : S.Open k
  /-- The verdict is that of a valid block. -/
  valid : S.mode = 0#64 ∧ S.code = 0#64
  /-- The active chain is on its way along the branch. -/
  advanced : Advanced K bs fits V a n none S.view

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs t x y b : Word} {a k n cap bound : Nat}
  {r u q : Nat → Word} {m mid heap : Memory} {V : ChainView} {R ts rs : List (Word × Nat)}
  {bs : Branch} {xs : List Word} {S : StepPoint}

/-- The state after a change of the vector. -/
theorem Climbing.renew {b' : Word} {cap' d : Nat} {xs' : List Word} {S' : StepPoint}
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (here : StepHere p lib H W K A fs r m V R ts x y S' heap)
    (same : S'.stage = S.stage ∧ S'.view = S.view ∧ S'.mode = S.mode ∧ S'.code = S.code ∧
      S'.flag = S.flag)
    (copies : ∀ s ∈ lastParts r, Copy mid heap s.1 s.1 s.2) (regs : StepRegs K r t q)
    (vector : EntryVector (user p) H (r 4 - 280#64) b' cap' xs' heap)
    (blocks : S'.blocks = vectorBlocks b' cap') (cost : S'.cost ≤ d) :
    Climbing p lib H W K A fits fs r m k V R ts x y t bs a n d b' cap' xs' S' q heap := by
  obtain ⟨stage, view, mode, code, flag⟩ := same
  exact ⟨h.toStepFrame.renew here copies regs vector blocks cost flag,
    h.stage.calm stage (view ▸ rfl),
    ⟨mode.trans h.valid.1, code.trans h.valid.2⟩, view ▸ h.advanced⟩

/-- The state survives new values of some variables and of the other registers. -/
theorem Climbing.vary
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968))
    (step : Changes (briefParts r) mid heap)
    (regs : StepRegs K r t q) :
    Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S q heap :=
  ⟨h.toStepFrame.vary stack step regs, h.stage, h.valid, h.advanced⟩

/-- A function that needs only the stack has returned. -/
theorem Climbing.called {d : Nat}
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (step : Since H [] rs d mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r)) (regs : StepRegs K r t q) :
    Climbing p lib H W K A fits fs r m k V R ts x y t bs a n (bound + d) b cap xs
      { S with cost := S.cost + d } q heap :=
  ⟨h.toStepFrame.called step same inside regs, h.stage, h.valid, h.advanced⟩

/-- The program has emptied the vector. -/
theorem Climbing.clear
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968))
    (step : Changes ((r 4 - 272#64, 8) :: briefParts r) mid heap)
    (value : readLE heap (r 4 - 272#64) 8 = b) (regs : StepRegs K r t q) :
    Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S q heap :=
  ⟨h.toStepFrame.clear stack step value regs, h.stage, h.valid, h.advanced⟩

/-- The program has stored one more entry. -/
theorem Climbing.push {v : Word}
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)) (space : xs.length < cap)
    (step : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8), (r 4 - 272#64, 8)] mid heap)
    (value : readLE heap (b + BitVec.ofNat 64 (8 * xs.length)) 8 = v)
    (last : readLE heap (r 4 - 272#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + 1)))
    (regs : StepRegs K r t q) :
    Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap (xs ++ [v]) S q
      heap :=
  ⟨h.toStepFrame.push stack space step value last regs, h.stage, h.valid, h.advanced⟩

/-- A function of the node that does not change the chain selection has returned. The node has `j`
references to the block of the caller now. -/
theorem Climbing.quiet {c j z : Nat} {o q' : Nat → Word} {i : Stage} {V' : ChainView}
    {R' E' : List (Word × Nat)}
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : o 4 = r 4 - 400#64) (step : NodeStep (user p) H W K c 1048576 S.view S.rest []
        (stackTop o) mid
      (Rests K ⟨j, true, z⟩ S.view []) q heap i V' R' E') (same : Frozen (user p) mid heap)
    (regs : StepRegs K r t q') (le : z ≤ S.view.active.length) :
    Climbing p lib H W K A fits fs r m j V R ts x y t bs a n (bound + c) b cap xs
        ⟨i, V', R', S.mode, S.code, S.texts, S.blocks, S.cost + c, S.flag⟩ q' heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨rfl, calm, rfl⟩ := step.out
  obtain ⟨frame, copies⟩ := h.toStepFrame.quiet stack step same regs
  exact ⟨⟨frame, ⟨z, rfl, calm.1 ▸ le⟩, h.valid,
    h.advanced.calm calm.1 calm.2 fun _ no => nomatch no⟩, copies⟩

/-- The program has changed the counter of references. The node has `j` references to the block of
the caller now. -/
theorem Climbing.counted {j z : Nat} {o : Nat → Word} {q s : Word × Nat}
    (h : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u mid)
    (own : s ∈ S.rest) (part : Part q s) (step : Changes [q] mid heap)
    (same : Frozen (user p) mid heap) (holds : W.Holds ⟨j, true, z⟩ S.view S.rest heap)
    (regs : StepRegs K r t o) (le : z ≤ S.view.active.length) :
    Climbing p lib H W K A fits fs r m j V R ts x y t bs a n bound b cap xs
        { S with stage := ⟨j, true, z⟩ } o heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨frame, copies⟩ := h.toStepFrame.counted own part step same holds regs
  exact ⟨⟨frame, ⟨z, rfl, le⟩, h.valid, h.advanced⟩, copies⟩

end BtcLean.Impl.ISA.X86.Chain
