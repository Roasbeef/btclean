import BtcLean.Impl.ISA.RV64.Chain.Step.ListVector
import BtcLean.Impl.ISA.X86.Chain.Step.StepCount
import BtcLean.Impl.ISA.X86.Chain.Step.StepPool

/-!
  # The frame of a step of Core's chain activation while it connects blocks on x86-64

  Checked claims:
  * `StepFrame.renew`: the frame after a change of the vector.
  * `StepFrame.vary`: the frame survives new values of some variables.
  * `StepFrame.called`: the frame after the call of a function that needs only the stack.
  * `StepFrame.clear`: the frame after the program has emptied the vector.
  * `StepFrame.push`: the frame after the store of one more entry.
  * `StepFrame.told`, `StepFrame.quiet`: the frame survives a function of the node.
  * `StepFrame.counted`: it survives a change of the counter of references.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory and the registers while the program connects blocks. The old tip is `t`. The vector
has the entries `xs` and room for `cap` entries in the block at `b`. -/
structure StepFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fs : Word) (r : Nat → Word) (m : Memory) (V : ChainView)
    (R ts : List (Word × Nat)) (x y t : Word) (bound : Nat) (b : Word) (cap : Nat)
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
  /-- The flag for a failed block has not changed. -/
  steady : S.flag = readLE m (r 8) 1

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fs t x y b : Word} {c cap bound : Nat} {r u : Nat → Word}
  {m mid heap : Memory} {V : ChainView} {R ts rs : List (Word × Nat)} {xs : List Word}
  {S : StepPoint} {out : NodeClaim}

/-- The variables that last: the arguments, the address of the pool, and whether the program has
disconnected a block. -/
abbrev lastParts (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 376#64, 32), (r 4 - 328#64, 8), (r 4 - 313#64, 1), (r 4 - 304#64, 8)]

/-- The variables that the program uses for a short time: some spilled registers, the height of the
last entry of the list, and two temporary pointers. The return address of a call is below them. -/
abbrev briefParts (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 400#64, 8), (r 4 - 392#64, 8), (r 4 - 344#64, 16), (r 4 - 320#64, 4), (r 4 - 312#64, 8),
    (r 4 - 296#64, 16)]

/-- The state after a change of the vector. -/
theorem StepFrame.renew {q : Nat → Word} {b' : Word} {cap' d : Nat} {xs' : List Word}
    {S' : StepPoint}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (here : StepHere p lib H W K A fs r m V R ts x y S' heap)
    (copies : ∀ s ∈ lastParts r, Copy mid heap s.1 s.1 s.2) (regs : StepRegs K r t q)
    (vector : EntryVector (user p) H (r 4 - 280#64) b' cap' xs' heap)
    (blocks : S'.blocks = vectorBlocks b' cap') (cost : S'.cost ≤ d)
    (flag : S'.flag = S.flag := by rfl) :
    StepFrame p lib H W K A fs r m V R ts x y t d b' cap' xs' S' q heap := by
  obtain ⟨_, _, ⟨z, ⟨s1, s2, s3, s4, s5⟩, pool, last⟩, _, _, _, steady⟩ := h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at copies
  obtain ⟨c1, c2, c3, c4⟩ := copies
  exact ⟨here, regs, ⟨z, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact,
    by x_fact⟩, vector, blocks, cost, flag.trans steady⟩

/-- These variables are apart from the variables that last. -/
theorem brief_apart : ∀ s ∈ lastParts r, ∀ q ∈ (r 4 - 272#64, 8) :: briefParts r,
    Apart q s := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by region, by region, by region, by region, by region, by region, by region⟩,
    ⟨by region, by region, by region, by region, by region, by region, by region⟩,
    ⟨by region, by region, by region, by region, by region, by region, by region⟩,
    by region, by region, by region, by region, by region, by region, by region⟩

/-- They are variables or return addresses. -/
private theorem brief_inside : ∀ q ∈ (r 4 - 272#64, 8) :: briefParts r,
    Part q (slotPart r) ∨ Part q (stepStack r) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.inl (by region), .inr (by region), .inl (by region), .inl (by region), .inl (by region),
    .inl (by region), .inl (by region)⟩

/-- The variables are apart from the block of the vector. -/
theorem StepFrame.object
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid) :
    Apart (slotPart r) (b, 8 * cap) := vector_apart fun s mem => by
  rw [← h.blocks] at mem
  exact ((List.pairwise_append.mp h.here.off).2.2 s mem (slotPart r) (by simp)).symm

/-- The stack is apart from this block too. -/
private theorem StepFrame.below
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid) :
    Apart (stepStack r) (b, 8 * cap) := vector_apart fun s mem => by
  rw [← h.blocks] at mem
  exact (h.here.run.own s (List.mem_append_left _ mem)).2 _ (.head _)

/-- These ranges are in use. -/
private theorem StepFrame.taken
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid) {q : Word × Nat}
    (part : Part q (slotPart r) ∨ Part q (stepStack r)) : H.Owned mid q.1 q.2 :=
  part.elim (used_part (h.here.run.own (slotPart r) (by simp)).1)
    (used_part (h.here.run.node.owned _ (.head _)))

/-- The state survives new values of these variables and of the other registers. -/
theorem StepFrame.vary {q : Nat → Word}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968))
    (step : Changes (briefParts r) mid heap) (regs : StepRegs K r t q) :
    StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S q heap := by
  have inside (q : Word × Nat) (mem : q ∈ briefParts r) := brief_inside q (.tail _ mem)
  refine h.renew (h.here.stored stack step inside) (fun s mem =>
    changes_copy step fun q brief => brief_apart s mem q (.tail _ brief)) regs (h.vector.past
      (.changes step fun q mem => h.taken (inside q mem)) ?_ (fun q mem =>
        (inside q mem).elim h.object.mono h.below.mono) (by simp)) h.blocks h.cost
  simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨by region, by region, by region, by region, by region, by region⟩

/-- A function that needs only the stack has returned. -/
theorem StepFrame.called {q : Nat → Word} {d : Nat}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (step : Since H [] rs d mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r)) (regs : StepRegs K r t q) :
    StepFrame p lib H W K A fs r m V R ts x y t (bound + d) b cap xs
      { S with cost := S.cost + d } q heap := by
  have own := (h.here.run.own (slotPart r) (by simp)).1
  have off (q : Word × Nat) (mem : q ∈ rs) : Apart q (slotPart r) :=
    (show Apart (stepStack r) (slotPart r) by region).mono (inside q mem)
  have still : Copy mid heap (r 4 - 392#64) (r 4 - 392#64) 144 := step.copy own off
  have slots {s : Word × Nat} (part : Part s (slotPart r)) : Copy mid heap s.1 s.1 s.2 :=
    copy_part still part
  refine h.renew (h.here.aside step same fun q mem => .inl (inside q mem)) ?_
    regs (h.vector.past step (fun q mem => (off q mem).mono_right (by region)) (fun q mem => ?_)
      (by simp)) h.blocks (Nat.add_le_add_right h.cost d)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨slots (s := (r 4 - 376#64, 32)) (by region), slots (s := (r 4 - 328#64, 8)) (by region),
      slots (s := (r 4 - 313#64, 1)) (by region), slots (s := (r 4 - 304#64, 8)) (by region)⟩
  · refine vector_apart fun s own => ?_
    rw [← h.blocks] at own
    exact ((h.here.run.own s (List.mem_append_left _ own)).2 _ (.head _)).mono (inside q mem)

/-- The program has emptied the vector. -/
theorem StepFrame.clear {q : Nat → Word}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968))
    (step : Changes ((r 4 - 272#64, 8) :: briefParts r) mid heap)
    (value : readLE heap (r 4 - 272#64) 8 = b) (regs : StepRegs K r t q) :
    StepFrame p lib H W K A fs r m V R ts x y t bound b cap [] S q heap := by
  have since : Since H [] ((r 4 - 272#64, 8) :: briefParts r) 0 mid heap :=
    .changes step fun q mem => h.taken (brief_inside q mem)
  have first : Copy mid heap (r 4 - 280#64) (r 4 - 280#64) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, by region, by region, by region, by region⟩)
  have edge : Copy mid heap (r 4 - 264#64) (r 4 - 264#64) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, by region, by region, by region, by region⟩)
  have vector := h.vector
  refine h.renew (h.here.stored stack step brief_inside) (fun s mem =>
    changes_copy step (brief_apart s mem)) regs ⟨vector.object, since.owned vector.taken, ?_, ?_,
      ?_, Nat.zero_le _, vector.small, vector.own, vector.live.imp id fun ⟨pos, nonzero, live⟩ =>
        ⟨pos, nonzero, since.blocks _ _ (by omega) nonzero live (by simp)⟩, vector.gap,
          fun i e item => by simp at item⟩ h.blocks h.cost
  · exact (read_copied first).trans vector.first
  · rw [List.length_nil]
    x_fact
  · have old := vector.edge
    x_fact

/-- The place of the end pointer of the vector. -/
private theorem field_place (e : Word) : e - 272#64 = e - 280#64 + 8#64 := by bv_decide

/-- The program has stored one more entry. -/
theorem StepFrame.push {q : Nat → Word} {v : Word}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)) (space : xs.length < cap)
    (step : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8), (r 4 - 272#64, 8)] mid heap)
    (value : readLE heap (b + BitVec.ofNat 64 (8 * xs.length)) 8 = v)
    (last : readLE heap (r 4 - 272#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + 1)))
    (regs : StepRegs K r t q) :
    StepFrame p lib H W K A fs r m V R ts x y t bound b cap (xs ++ [v]) S q
      heap := by
  have vector := h.vector
  have own := (h.here.run.own (slotPart r) (by simp)).1
  have object := h.object
  have place : Part (b + BitVec.ofNat 64 (8 * xs.length), 8) (b, 8 * cap) := part_slice (by omega)
  have field : Part (r 4 - 272#64, 8) (slotPart r) := by region
  have mine : (b, 8 * cap) ∈ S.blocks := by
    rw [h.blocks, vectorBlocks, ite_eq_right (by omega)]
    exact .head _
  have since : Since H [] [(b + BitVec.ofNat 64 (8 * xs.length), 8), (r 4 - 272#64, 8)] 0 mid
      heap := by
    refine .changes step ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part vector.block place, used_part own field⟩
  have write : RV64.Span (writes p) (r 4 - 272#64) 8 := by region
  have same : Frozen (user p) mid heap := changes_frozen (p := user p) step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(vector.cell space).write, write⟩)
  have at_ : r 4 - 272#64 = r 4 - 280#64 + 8#64 := field_place _
  refine h.renew (h.here.aside since same ?_) (fun s mem =>
    changes_copy step ?_) regs (vector.pushed space (by rwa [at_] at step) value
      (by rwa [at_] at last)) h.blocks h.cost
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr (.inr (.inr ⟨_, mine, place⟩)), .inr (.inl field)⟩
  · have inside : Part s (slotPart r) := by
      revert s
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region, by region, by region⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(object.symm.mono place).mono_right inside, brief_apart s mem _ (.head _)⟩

/-- The vector survives a function of the node. -/
private theorem StepFrame.kept {news : List (Word × Nat)}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (step : Moved H rs c mid heap news)
    (inside : ∀ q ∈ rs, q ∈ stepStack r :: (verdictParts A.verdict S.texts ++
      nodeParts K S.view S.rest)) : EntryVector (user p) H (r 4 - 280#64) b cap xs heap := by
  refine h.vector.moved step (fun q mem => ?_) fun q mem => vector_apart fun s own => ?_
  · exact ((h.here.run.own (slotPart r) (by simp)).2 q (inside q mem)).mono_right (by region)
  · rw [← h.blocks] at own
    exact (h.here.run.own s (List.mem_append_left _ own)).2 q (inside q mem)

/-- The slots survive a function of the node. -/
private theorem slots_kept
    (copies : ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2) :
    ∀ s ∈ lastParts r, Copy mid heap s.1 s.1 s.2 := by
  have copy := copies (slotPart r) (by simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨copy_part (q := (r 4 - 376#64, 32)) copy (by region),
    copy_part (q := (r 4 - 328#64, 8)) copy (by region),
      copy_part (q := (r 4 - 313#64, 1)) copy (by region),
        copy_part (q := (r 4 - 304#64, 8)) copy (by region)⟩

/-- A function of the node that gets the verdict has returned. -/
theorem StepFrame.told {i : Stage} {V' : ChainView} {R' us : List (Word × Nat)} {v w : Word}
    {o q q' : Nat → Word}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (stack : o 4 = r 4 - 400#64)
    (step : NodeStep (user p) H W K c 1048576 S.view S.rest (verdictParts A.verdict S.texts)
      (stackTop o) mid out q heap i V' R' (verdictParts A.verdict us))
    (same : Frozen (user p) mid heap) (reason : VerdictAt (user p) H A.verdict v w us heap)
    (regs : StepRegs K r t q') :
    StepFrame p lib H W K A fs r m V R ts x y t (bound + c) b cap xs
        ⟨i, V', R', v, w, us, S.blocks, S.cost + c, S.flag⟩ q' heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨here, copies⟩ := h.here.told stack step same reason
  exact ⟨h.renew here (slots_kept copies) regs (h.kept step.moved fun q mem => by
    rwa [callee_top stack] at mem) h.blocks (Nat.add_le_add_right h.cost c), copies⟩

/-- A function of the node that does not get the verdict has returned. -/
theorem StepFrame.quiet {i : Stage} {V' : ChainView} {R' : List (Word × Nat)} {o q q' : Nat → Word}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid)
    (stack : o 4 = r 4 - 400#64)
    (step : NodeStep (user p) H W K c 1048576 S.view S.rest [] (stackTop o) mid out q heap i V' R'
        [])
    (same : Frozen (user p) mid heap) (regs : StepRegs K r t q') :
    StepFrame p lib H W K A fs r m V R ts x y t (bound + c) b cap xs
        ⟨i, V', R', S.mode, S.code, S.texts, S.blocks, S.cost + c, S.flag⟩ q' heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨here, copies⟩ := h.here.quiet stack step same
  refine ⟨h.renew here (slots_kept copies) regs (h.kept step.moved fun q mem => ?_) h.blocks
    (Nat.add_le_add_right h.cost c), copies⟩
  rw [callee_top stack] at mem
  exact (List.mem_cons.mp mem).elim (fun e => e ▸ .head _) fun mem =>
    .tail _ (List.mem_append_right _ mem)

/-- The program has changed the counter of references, which is a part of the node. -/
theorem StepFrame.counted {j : Stage} {o : Nat → Word} {q s : Word × Nat}
    (h : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u mid) (own : s ∈ S.rest)
    (part : Part q s) (step : Changes [q] mid heap) (same : Frozen (user p) mid heap)
    (holds : W.Holds j S.view S.rest heap) (regs : StepRegs K r t o) :
    StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs { S with stage := j } o heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨here, copies⟩ := h.here.counted own part step same holds
  have since : Since H [] [q] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (h.here.run.node.used s own) part))
  have done : Moved H [s] 0 mid heap [] := since.moved (by simp)
    (List.forall_mem_singleton.mpr ⟨s, .head _, part⟩) (by simp)
  exact ⟨h.renew here (slots_kept copies) regs (h.kept done (List.forall_mem_singleton.mpr
    (.tail _ (List.mem_append_right _ (List.mem_append_right _ own))))) h.blocks h.cost, copies⟩

end BtcLean.Impl.ISA.X86.Chain
