import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.RV64.Chain.Step.StepEntry
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPoint

/-!
  # The memory during a step of Core's chain activation on RV64

  Checked claims:
  * `StepHere.clear`: what the program changes is apart from the saved registers, the pointers and
    the flag of the caller, and the verdict.
  * `StepHere.aside`: the description survives a step of the program in its own ranges.
  * `StepHere.stored`: so it survives new values of the variables.
  * `StepHere.quiet`: it survives a function that does not touch the verdict.
  * `StepHere.told`: it survives a function that gets the verdict.
  * `StepHere.ready`, `StepHere.bare`: the program can call such functions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The program has started with the registers `r` and the memory `m`, and it has reached the
point `S`. -/
structure StepHere (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (cell : Word) (r : Nat → Word) (m : Memory) (V : ChainView)
    (R ts : List (Word × Nat)) (x y : Word) (S : StepPoint) (heap : Memory) : Prop where
  /-- The saved registers and the guard. -/
  saved : SelectSaved p lib cell r heap
  /-- The node and the ranges. -/
  run : NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m S.stage S.view S.rest
    (verdictParts A.verdict S.texts) (stepOwn r S.blocks) S.blocks S.cost heap
  /-- The own ranges do not overlap. -/
  off : (stepOwn r S.blocks).Pairwise Apart
  /-- The verdict. -/
  reason : VerdictAt p H A.verdict S.mode S.code S.texts heap
  /-- The pointers of the caller. -/
  pair : readLE heap (r 13) 8 = x ∧ readLE heap (r 13 + 8#64) 8 = y
  /-- The flag for a failed block. -/
  flag : readLE heap (r 14) 1 = S.flag

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {cell : Word} {r u q : Nat → Word} {m mid heap : Memory} {V : ChainView}
  {R ts rs : List (Word × Nat)} {x y : Word} {S : StepPoint} {c : Nat} {out : NodeClaim}

/-- The stack of the callees is a part of the stack. -/
theorem step_deep : ∃ s ∈ stepRanges r K A V R ts, Part (stepStack r) s :=
  ⟨_, .head _, .head (by decide)⟩

/-- A part of a range has the same bytes if the range has them. -/
theorem copy_part {q s : Word × Nat} (copy : Copy mid heap s.1 s.1 s.2) (part : Part q s) :
    Copy mid heap q.1 q.1 q.2 := fun i lt => by
  obtain ⟨j, less, same⟩ := (part _ (hits_offset lt)).offset
  have := copy j less
  rwa [show s.1 + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i from same] at this

/-- The saved registers are above the texts. -/
private theorem frame_part : Part (r 2 - 120#64, 120) (highPart r) := by region

/-- What the program changes itself is apart from the saved registers, the pointers of the caller,
the verdict and the flag for a failed block. -/
theorem StepHere.clear (h : StepHere p lib H W K A cell r m V R ts x y S mid)
    {q : Word × Nat} (part : Part q (stepStack r) ∨ Part q (slotPart r) ∨
      Part q (r 2 - 192#64, 72) ∨ ∃ b ∈ S.blocks, Part q b) :
    Apart q (r 2 - 120#64, 120) ∧ Apart q (r 13, 16) ∧ Apart q (A.verdict, 72) ∧
      Apart q (r 14, 1) := by
  obtain ⟨_, low, cross⟩ := List.pairwise_append.mp h.off
  simp only [List.pairwise_cons, List.forall_mem_cons] at low cross
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := h.run.own s mem
  have verdict : (A.verdict, 72) ∈ stepStack r :: (verdictParts A.verdict S.texts ++
    nodeParts K S.view S.rest) := .tail _ (List.mem_append_left _ (.head _))
  rcases part with part | part | part | ⟨b, mem, part⟩
  · exact ⟨((own (highPart r) (by simp)).2 _ (.head _)).mono part |>.mono_right frame_part,
      ((own (r 13, 16) (by simp)).2 _ (.head _)).mono part,
      ((h.run.extra (A.verdict, 72) (.head _)).2 _ (.head _)).mono part,
      ((own (r 14, 1) (by simp)).2 _ (.head _)).mono part⟩
  · exact ⟨(low.1.1.mono part).mono_right frame_part, low.1.2.1.mono part,
      ((own (slotPart r) (by simp)).2 _ verdict).symm.mono part, low.1.2.2.1.mono part⟩
  · have high : Part q (highPart r) := part.trans (.head (by decide))
    exact ⟨(show Apart (r 2 - 192#64, 72) (r 2 - 120#64, 120) by region).mono part,
      low.2.1.1.mono high, ((own (highPart r) (by simp)).2 _ verdict).symm.mono high,
      low.2.1.2.1.mono high⟩
  · exact ⟨((cross b mem).2.1.mono part).mono_right frame_part, (cross b mem).2.2.1.mono part,
      ((own b (List.mem_append_left _ mem)).2 _ verdict).symm.mono part,
      (cross b mem).2.2.2.1.mono part⟩

/-- A step of the program in its own ranges. -/
theorem StepHere.aside (h : StepHere p lib H W K A cell r m V R ts x y S mid)
    (step : Since H [] rs c mid heap) (same : Frozen p mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r) ∨ Part q (slotPart r) ∨ Part q (r 2 - 192#64, 72) ∨
      ∃ b ∈ S.blocks, Part q b) :
    StepHere p lib H W K A cell r m V R ts x y { S with cost := S.cost + c } heap := by
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := (h.run.own s mem).1
  have frame := step.copy (used_part (own (highPart r) (by simp)) frame_part) fun q mem =>
    (h.clear (inside q mem)).1
  have given := step.copy (own (r 13, 16) (by simp)) fun q mem => (h.clear (inside q mem)).2.1
  have byte := step.copy (own (r 14, 1) (by simp)) fun q mem => (h.clear (inside q mem)).2.2.2
  obtain ⟨one, two⟩ := h.pair
  have flag := h.flag
  refine ⟨h.saved.copied same frame, h.run.aside step same step_deep (by simp) (fun q mem => ?_)
    (by simp) (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem, h.off, h.reason.since step
      (h.run.extra (A.verdict, 72) (.head _)).1 fun q mem => (h.clear (inside q mem)).2.2.1,
    ⟨by rv_fact, by rv_fact⟩, by rv_fact⟩
  rcases inside q mem with part | part | part | ⟨b, mem, part⟩
  · exact .inl part
  · exact .inr ⟨slotPart r, by simp, part, .inl ⟨_, .head _, by region⟩⟩
  · exact .inr ⟨highPart r, by simp, part.trans (.head (by decide)), .inl ⟨_, .head _, by region⟩⟩
  · exact .inr ⟨b, List.mem_append_left _ mem, part, .inr mem⟩

/-- The program has changed its variables. -/
theorem StepHere.stored (h : StepHere p lib H W K A cell r m V R ts x y S mid)
    (stack : Owned p.readable p.writable 16 (stepWhole r)) (step : Changes rs mid heap)
    (inside : ∀ q ∈ rs, Part q (slotPart r)) :
    StepHere p lib H W K A cell r m V R ts x y S heap := by
  have whole : Changes [slotPart r] mid heap :=
    step.parts fun q mem => ⟨_, .head _, inside q mem⟩
  have write : Span p.writable (r 2 - 432#64) 128 := by region
  have taken := (h.run.own (slotPart r) (by simp)).1
  exact h.aside (.changes whole (List.forall_mem_singleton.mpr taken))
    (changes_frozen whole (List.forall_mem_singleton.mpr write))
      (List.forall_mem_singleton.mpr (.inr (.inl .refl)))

/-- A call keeps the saved registers, the pointers of the caller and the flag. -/
theorem StepHere.kept (h : StepHere p lib H W K A cell r m V R ts x y S mid)
    (same : Frozen p mid heap)
    (copies : ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2) :
    SelectSaved p lib cell r heap ∧ (readLE heap (r 13) 8 = x ∧ readLE heap (r 13 + 8#64) 8 = y) ∧
      readLE heap (r 14) 1 = S.flag := by
  have frame := copy_part (copies (highPart r) (by simp)) frame_part
  have given := copies (r 13, 16) (by simp)
  have byte := copies (r 14, 1) (by simp)
  obtain ⟨one, two⟩ := h.pair
  have flag := h.flag
  exact ⟨h.saved.copied same frame, ⟨by rv_fact, by rv_fact⟩, by rv_fact⟩

/-- The stack of a callee. -/
theorem callee_stack (stack : u 2 = r 2 - 432#64) : callStack 1048576 u = stepStack r := by
  rw [callStack, stack, BitVec.sub_sub]
  rfl

/-- A function of the node that gets the verdict has returned. -/
theorem StepHere.told {i : Stage} {V' : ChainView} {R' us : List (Word × Nat)} {a b : Word}
    (h : StepHere p lib H W K A cell r m V R ts x y S mid) (stack : u 2 = r 2 - 432#64)
    (step : NodeStep p H W K c 1048576 S.view S.rest (verdictParts A.verdict S.texts) u mid out q
      heap i V' R' (verdictParts A.verdict us)) (same : Frozen p mid heap)
    (reason : VerdictAt p H A.verdict a b us heap) :
    StepHere p lib H W K A cell r m V R ts x y
        ⟨i, V', R', a, b, us, S.blocks, S.cost + c, S.flag⟩ heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨run, copies⟩ := h.run.call step same (callee_stack stack) step_deep
  obtain ⟨saved, pair, flag⟩ := h.kept same copies
  exact ⟨⟨saved, run, h.off, reason, pair, flag⟩, copies⟩

/-- A function of the node that does not get the verdict has returned. -/
theorem StepHere.quiet {i : Stage} {V' : ChainView} {R' : List (Word × Nat)}
    (h : StepHere p lib H W K A cell r m V R ts x y S mid) (stack : u 2 = r 2 - 432#64)
    (step : NodeStep p H W K c 1048576 S.view S.rest [] u mid out q heap i V' R' [])
    (same : Frozen p mid heap) :
    StepHere p lib H W K A cell r m V R ts x y
        ⟨i, V', R', S.mode, S.code, S.texts, S.blocks, S.cost + c, S.flag⟩ heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  have apart (q : Word × Nat) (mem : q ∈ stepOwn r S.blocks) (s : Word × Nat)
      (own : s ∈ verdictParts A.verdict S.texts) : Apart s q :=
    (h.run.own q mem).2 s (.tail _ (List.mem_append_left _ own))
  have wide := h.run.trade (E' := []) (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) (by simp)
    (fun q mem => ⟨.part mem .refl, by simp⟩) fun q mem => .part (List.mem_append_right _
      (by rwa [List.append_nil] at mem)) .refl
  obtain ⟨run, copies⟩ := wide.call step same (callee_stack stack) step_deep
  have own : ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := fun q mem =>
    copies q (List.mem_append_right _ mem)
  obtain ⟨saved, pair, flag⟩ := h.kept same own
  refine ⟨⟨saved, run.trade (fun q mem => .part (List.mem_append_right _ (List.mem_append_left _
    mem)) .refl) (fun q mem => ⟨.part (List.mem_append_right _ (List.mem_append_right _ mem)) .refl,
      apart q mem⟩) fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl,
    h.off, h.reason.moved step.moved (h.run.extra _ (.head _)).1 fun q mem s other => ?_, pair,
    flag⟩, own⟩
  rw [callee_stack stack] at other
  exact (h.run.extra q mem).2 s (by simpa using other)

/-- The program can call a function of the node that gets the verdict. -/
theorem StepHere.ready (h : StepHere p lib H W K A cell r m V R ts x y S mid)
    (stack : u 2 = r 2 - 432#64) (link : (u 1).toNat % 2 = 0)
    (own : Owned p.readable p.writable 16 (stepWhole r))
    (room : ∃ j, H.room m (j + (S.cost + c))) :
    CallReady p H W K m c 1048576 S.stage S.view S.rest (verdictParts A.verdict S.texts) u mid := by
  have same := callee_stack stack
  exact ⟨h.run.later, link, same ▸ by region, same ▸ h.run.node, same ▸ h.run.extra,
    h.run.left room⟩

/-- The program can call a function of the node that does not get the verdict. -/
theorem StepHere.bare (h : StepHere p lib H W K A cell r m V R ts x y S mid)
    (stack : u 2 = r 2 - 432#64) (link : (u 1).toNat % 2 = 0)
    (own : Owned p.readable p.writable 16 (stepWhole r))
    (room : ∃ j, H.room m (j + (S.cost + c))) :
    CallReady p H W K m c 1048576 S.stage S.view S.rest [] u mid :=
  { h.ready stack link own room with extra := by simp }

end BtcLean.Impl.ISA.RV64.Chain
