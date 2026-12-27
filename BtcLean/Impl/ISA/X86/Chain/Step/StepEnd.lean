import BtcLean.Impl.ISA.X86.Chain.Step.StepFrame

/-!
  # The end of a step of Core's chain activation on x86-64

  Checked claims:
  * `StepFrame.finish`: the program can leave the loop that connects blocks.
  * `StepEnd.quiet`: the state survives a function that does not change the chain selection.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory and the registers after the last block. The verdict is that of a valid block. The
vector has the entries `xs` and room for `cap` entries in the block at `b`. -/
structure StepEnd (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fs : Word) (r : Nat → Word) (m : Memory) (k : Nat)
    (V : ChainView) (R ts : List (Word × Nat)) (x y t : Word) (bound : Nat) (b : Word) (cap : Nat)
    (xs : List Word) (S : StepPoint) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The memory. -/
  here : StepHere p lib H W K A fs r m V R ts x y S heap
  /-- The registers. -/
  regs : StepRegs K r t u
  /-- The variables. -/
  vars : ∃ z, StepVars A r z heap
  /-- The vector. -/
  vector : EntryVector (user p) H (r 4 - 280#64) b cap xs heap
  /-- The program has the block of the vector. -/
  blocks : S.blocks = vectorBlocks b cap
  /-- The cost. -/
  cost : S.cost ≤ bound
  /-- The node has the pool. -/
  stage : S.Open k
  /-- The verdict is that of a valid block. -/
  valid : S.mode = 0#64 ∧ S.code = 0#64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fs t x y b : Word} {c k cap bound : Nat} {r u : Nat → Word}
  {m mid heap : Memory} {V : ChainView} {R ts : List (Word × Nat)} {xs : List Word} {S : StepPoint}

/-- The program leaves the loop. -/
theorem StepFrame.finish
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap)
    (stage : S.Open k) (valid : S.mode = 0#64 ∧ S.code = 0#64) :
    StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap :=
  ⟨h.here, h.regs, h.vars, h.vector, h.blocks, h.cost, stage, valid⟩

/-- A function that does not change the chain selection has returned. -/
theorem StepEnd.quiet {i : Stage} {V' : ChainView} {R' E' : List (Word × Nat)}
    {o q q' : Nat → Word}
    (h : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u mid)
    (stack : o 4 = r 4 - 400#64)
    (step : NodeStep (user p) H W K c 1048576 S.view S.rest [] (stackTop o) mid
      (Rests K S.stage S.view []) q heap i V' R' E') (same : Frozen (user p) mid heap)
    (regs : StepRegs K r t q') :
    StepEnd p lib H W K A fs r m k V R ts x y t (bound + c) b cap xs
        ⟨S.stage, V', R', S.mode, S.code, S.texts, S.blocks, S.cost + c, S.flag⟩ q' heap ∧
      Calm K S.view V' := by
  obtain ⟨rfl, calm, rfl⟩ := step.out
  obtain ⟨here, copies⟩ := h.here.quiet stack step same
  have copy := copies (slotPart r) (by simp)
  obtain ⟨z, vars⟩ := h.vars
  refine ⟨⟨here, regs, ⟨z, vars.copied copy⟩, ?_, h.blocks, Nat.add_le_add_right h.cost c,
    h.stage.calm rfl calm.1, h.valid⟩, calm⟩
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) (q : Word × Nat)
      (inside : q ∈ RV64.Chain.callStack 1048576 (stackTop o) :: ([] ++ nodeParts K S.view S.rest))
          :
      Apart q s := by
    rw [callee_top stack] at inside
    exact (h.here.run.own s mem).2 q ((List.mem_cons.mp inside).elim (fun e => e ▸ .head _)
      fun inside => .tail _ (List.mem_append_right _ inside))
  refine h.vector.moved step.moved (fun q mem => ?_) fun q mem => vector_apart fun s mine => ?_
  · exact (own (slotPart r) (by simp) q mem).mono_right (by region)
  · rw [← h.blocks] at mine
    exact own s (List.mem_append_left _ mine) q mem

end BtcLean.Impl.ISA.X86.Chain
