import BtcLean.Impl.ISA.RV64.Chain.Step.StepHere
import BtcLean.Impl.ISA.X86.Chain.Step.StepEntry

/-!
  # The memory during a step of Core's chain activation on x86-64

  Checked claims:
  * `StepSaved.copied`: the saved registers survive a step that keeps the frame.
  * `StepHere.clear`: what the program changes is apart from the saved registers, the pointers and
    the flag of the caller, and the verdict.
  * `StepHere.aside`: the description survives a step of the program in its own ranges.
  * `StepHere.stored`: so it survives new values of the variables and the store of a return address.
  * `StepHere.quiet`: it survives a function that does not touch the verdict.
  * `StepHere.told`: it survives a function that gets the verdict.
  * `StepHere.ready`, `StepHere.bare`: the program can call such functions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The host, the code, the return address, the saved registers and the copy of the guard. -/
def StepSaved (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (m heap : Memory) :
    Prop :=
  Host p lib fs ∧ ChainCode p heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
theorem StepSaved.copied {p : Permissions} {lib : Library} {fs : Word} {r : Nat → Word}
    {m mid heap : Memory} (saved : StepSaved p lib fs r m mid) (same : Frozen (user p) mid heap)
    (top : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) : StepSaved p lib fs r m heap := by
  obtain ⟨host, code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨host, code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact⟩

/-- The program has started with the registers `r` and the memory `m`, and it has reached the
point `S`. -/
structure StepHere (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fs : Word) (r : Nat → Word) (m : Memory) (V : ChainView)
    (R ts : List (Word × Nat)) (x y : Word) (S : StepPoint) (heap : Memory) : Prop where
  /-- The saved registers and the guard. -/
  saved : StepSaved p lib fs r m heap
  /-- The node and the ranges. -/
  run : NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m S.stage S.view S.rest
    (verdictParts A.verdict S.texts) (stepOwn r S.blocks) S.blocks S.cost heap
  /-- The own ranges do not overlap. -/
  off : (stepOwn r S.blocks).Pairwise Apart
  /-- The verdict. -/
  reason : VerdictAt (user p) H A.verdict S.mode S.code S.texts heap
  /-- The pointers of the caller. -/
  pair : readLE heap (r 1) 8 = x ∧ readLE heap (r 1 + 8#64) 8 = y
  /-- The flag for a failed block. -/
  flag : readLE heap (r 8) 1 = S.flag

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fs : Word} {r u q : Nat → Word} {m mid heap : Memory} {V : ChainView}
  {R ts rs : List (Word × Nat)} {x y : Word} {S : StepPoint} {c : Nat} {out : NodeClaim}

/-- The stack of the callees is a part of the stack. -/
theorem step_deep : ∃ s ∈ stepRanges r K A V R ts, Part (stepStack r) s :=
  ⟨_, .head _, .head (by decide)⟩

/-- The saved registers are above the texts. -/
private theorem frame_part : Part (savedPart r) (highPart r) := by region

/-- What the program changes itself is apart from the saved registers, the pointers of the caller,
the verdict and the flag for a failed block. -/
theorem StepHere.clear (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    {q : Word × Nat} (part : Part q (stepStack r) ∨ Part q (slotPart r) ∨
      Part q (tempPart r) ∨ ∃ b ∈ S.blocks, Part q b) :
    Apart q (savedPart r) ∧ Apart q (r 1, 16) ∧ Apart q (A.verdict, 72) ∧
      Apart q (r 8, 1) := by
  obtain ⟨_, low, cross⟩ := List.pairwise_append.mp h.off
  simp only [List.pairwise_cons, List.forall_mem_cons] at low cross
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := h.run.own s mem
  have verdict : (A.verdict, 72) ∈ stepStack r :: (verdictParts A.verdict S.texts ++
    nodeParts K S.view S.rest) := .tail _ (List.mem_append_left _ (.head _))
  rcases part with part | part | part | ⟨b, mem, part⟩
  · exact ⟨((own (highPart r) (by simp)).2 _ (.head _)).mono part |>.mono_right frame_part,
      ((own (r 1, 16) (by simp)).2 _ (.head _)).mono part,
      ((h.run.extra (A.verdict, 72) (.head _)).2 _ (.head _)).mono part,
      ((own (r 8, 1) (by simp)).2 _ (.head _)).mono part⟩
  · exact ⟨(low.1.1.mono part).mono_right frame_part, low.1.2.1.mono part,
      ((own (slotPart r) (by simp)).2 _ verdict).symm.mono part, low.1.2.2.1.mono part⟩
  · have high : Part q (highPart r) := part.trans (.head (by decide))
    exact ⟨(show Apart (tempPart r) (savedPart r) by region).mono part,
      low.2.1.1.mono high, ((own (highPart r) (by simp)).2 _ verdict).symm.mono high,
      low.2.1.2.1.mono high⟩
  · exact ⟨((cross b mem).2.1.mono part).mono_right frame_part, (cross b mem).2.2.1.mono part,
      ((own b (List.mem_append_left _ mem)).2 _ verdict).symm.mono part,
      (cross b mem).2.2.2.1.mono part⟩

/-- A step of the program in its own ranges. -/
theorem StepHere.aside (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (step : Since H [] rs c mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r) ∨ Part q (slotPart r) ∨ Part q (tempPart r) ∨
      ∃ b ∈ S.blocks, Part q b) :
    StepHere p lib H W K A fs r m V R ts x y { S with cost := S.cost + c } heap := by
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := (h.run.own s mem).1
  have frame := step.copy (used_part (own (highPart r) (by simp)) frame_part) fun q mem =>
    (h.clear (inside q mem)).1
  have given := step.copy (own (r 1, 16) (by simp)) fun q mem => (h.clear (inside q mem)).2.1
  have byte := step.copy (own (r 8, 1) (by simp)) fun q mem => (h.clear (inside q mem)).2.2.2
  obtain ⟨one, two⟩ := h.pair
  have flag := h.flag
  refine ⟨h.saved.copied same frame, h.run.aside step same step_deep (by simp) (fun q mem => ?_)
    (by simp) (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem, h.off, h.reason.since step
      (h.run.extra (A.verdict, 72) (.head _)).1 fun q mem => (h.clear (inside q mem)).2.2.1,
    ⟨by x_fact, by x_fact⟩, by x_fact⟩
  rcases inside q mem with part | part | part | ⟨b, mem, part⟩
  · exact .inl part
  · exact .inr ⟨slotPart r, by simp, part, .inl ⟨_, .head _, by region⟩⟩
  · exact .inr ⟨highPart r, by simp, part.trans (.head (by decide)), .inl ⟨_, .head _, by region⟩⟩
  · exact .inr ⟨b, List.mem_append_left _ mem, part, .inr mem⟩

/-- The program has changed its variables or has stored the return address of a call. -/
theorem StepHere.stored (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)) (step : Changes rs mid heap)
    (inside : ∀ q ∈ rs, Part q (slotPart r) ∨ Part q (stepStack r)) :
    StepHere p lib H W K A fs r m V R ts x y S heap := by
  have whole : Changes [slotPart r, stepStack r] mid heap :=
    step.parts fun q mem => (inside q mem).elim (fun part => ⟨_, .head _, part⟩)
      fun part => ⟨_, .tail _ (.head _), part⟩
  have write : RV64.Span (writes p) (r 4 - 392#64) 144 := by region
  have write' : RV64.Span (writes p) (r 4 - 1048968#64) 1048576 := by region
  have taken := (h.run.own (slotPart r) (by simp)).1
  exact h.aside (.changes whole (List.forall_mem_cons.mpr ⟨taken, List.forall_mem_singleton.mpr
    (h.run.node.owned _ (.head _))⟩)) (changes_frozen (p := user p) whole (List.forall_mem_cons.mpr
      ⟨write, List.forall_mem_singleton.mpr write'⟩)) (List.forall_mem_cons.mpr ⟨.inr (.inl .refl),
        List.forall_mem_singleton.mpr (.inl .refl)⟩)

/-- A call keeps the saved registers, the pointers of the caller and the flag. -/
theorem StepHere.kept (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (same : Frozen (user p) mid heap)
    (copies : ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2) :
    StepSaved p lib fs r m heap ∧ (readLE heap (r 1) 8 = x ∧ readLE heap (r 1 + 8#64) 8 = y) ∧
      readLE heap (r 8) 1 = S.flag := by
  have frame := copy_part (copies (highPart r) (by simp)) frame_part
  have given := copies (r 1, 16) (by simp)
  have byte := copies (r 8, 1) (by simp)
  obtain ⟨one, two⟩ := h.pair
  have flag := h.flag
  exact ⟨h.saved.copied same frame, ⟨by x_fact, by x_fact⟩, by x_fact⟩

/-- The end of the stack of a callee. -/
theorem callee_low (stack : u 4 = r 4 - 400#64) :
    u 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048968#64 := by
  rw [stack]
  bv_decide

/-- The callee may write its stack. -/
theorem callee_own (stack : u 4 = r 4 - 400#64)
    (own : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)) :
    Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 1048576, 1048576 - 8) := by
  rw [callee_low stack]
  change Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048568)
  region

/-- The stack of a callee. -/
theorem callee_stack (stack : u 4 = r 4 - 400#64) : callStack 1048576 u = stepStack r :=
  Prod.ext (callee_low stack) rfl

/-- The stack of a callee in the terms of the RV64 proofs. -/
theorem callee_top (stack : u 4 = r 4 - 400#64) :
    RV64.Chain.callStack 1048576 (stackTop u) = stepStack r :=
  (callStack_top _ u).trans (callee_stack stack)

/-- A function of the node that gets the verdict has returned. -/
theorem StepHere.told {i : Stage} {V' : ChainView} {R' us : List (Word × Nat)} {a b : Word}
    (h : StepHere p lib H W K A fs r m V R ts x y S mid) (stack : u 4 = r 4 - 400#64)
    (step : NodeStep (user p) H W K c 1048576 S.view S.rest (verdictParts A.verdict S.texts)
        (stackTop u)
      mid out q heap i V' R' (verdictParts A.verdict us)) (same : Frozen (user p) mid heap)
    (reason : VerdictAt (user p) H A.verdict a b us heap) :
    StepHere p lib H W K A fs r m V R ts x y
        ⟨i, V', R', a, b, us, S.blocks, S.cost + c, S.flag⟩ heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  obtain ⟨run, copies⟩ := h.run.call step same (callee_top stack) step_deep
  obtain ⟨saved, pair, flag⟩ := h.kept same copies
  exact ⟨⟨saved, run, h.off, reason, pair, flag⟩, copies⟩

/-- A function of the node that does not get the verdict has returned. -/
theorem StepHere.quiet {i : Stage} {V' : ChainView} {R' : List (Word × Nat)}
    (h : StepHere p lib H W K A fs r m V R ts x y S mid) (stack : u 4 = r 4 - 400#64)
    (step : NodeStep (user p) H W K c 1048576 S.view S.rest [] (stackTop u) mid out q heap i V' R'
        [])
    (same : Frozen (user p) mid heap) :
    StepHere p lib H W K A fs r m V R ts x y
        ⟨i, V', R', S.mode, S.code, S.texts, S.blocks, S.cost + c, S.flag⟩ heap ∧
      ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := by
  have apart (q : Word × Nat) (mem : q ∈ stepOwn r S.blocks) (s : Word × Nat)
      (own : s ∈ verdictParts A.verdict S.texts) : Apart s q :=
    (h.run.own q mem).2 s (.tail _ (List.mem_append_left _ own))
  have wide := h.run.trade (E' := []) (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) (by simp)
    (fun q mem => ⟨.part mem .refl, by simp⟩) fun q mem => .part (List.mem_append_right _
      (by rwa [List.append_nil] at mem)) .refl
  obtain ⟨run, copies⟩ := wide.call step same (callee_top stack) step_deep
  have own : ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := fun q mem =>
    copies q (List.mem_append_right _ mem)
  obtain ⟨saved, pair, flag⟩ := h.kept same own
  refine ⟨⟨saved, run.trade (fun q mem => .part (List.mem_append_right _ (List.mem_append_left _
    mem)) .refl) (fun q mem => ⟨.part (List.mem_append_right _ (List.mem_append_right _ mem)) .refl,
      apart q mem⟩) fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl,
    h.off, h.reason.moved step.moved (h.run.extra _ (.head _)).1 fun q mem s other => ?_, pair,
    flag⟩, own⟩
  rw [callee_top stack] at other
  exact (h.run.extra q mem).2 s (by simpa using other)

/-- The return address of a call is a constant. -/
theorem callee_link {v : Word} (stack : u 4 = r 4 - 400#64)
    (ret : readLE mid (r 4 - 400#64) 8 = v) (small : v.toNat < 2 ^ 47 := by decide) :
    Canonical (readLE mid (u 4) 8) := by
  rw [stack, ret]
  exact small

/-- The program can call a function of the node that gets the verdict. -/
theorem StepHere.ready (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (own : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)) (stack : u 4 = r 4 - 400#64)
    (link : Canonical (readLE mid (u 4) 8)) (df : Forward u)
    (room : ∃ j, H.room m (j + (S.cost + c))) :
    CallReady p H W K m c 1048576 S.stage S.view S.rest (verdictParts A.verdict S.texts) u mid := by
  have same := callee_stack stack
  exact ⟨h.run.later, link, by rw [stack]; region, df,
    callee_own stack own,
    same ▸ h.run.node, same ▸ h.run.extra, h.run.left room⟩

/-- The program can call a function of the node that does not get the verdict. -/
theorem StepHere.bare (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (own : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)) (stack : u 4 = r 4 - 400#64)
    (link : Canonical (readLE mid (u 4) 8)) (df : Forward u)
    (room : ∃ j, H.room m (j + (S.cost + c))) :
    CallReady p H W K m c 1048576 S.stage S.view S.rest [] u mid :=
  { h.ready own stack link df room with extra := by simp }

end BtcLean.Impl.ISA.X86.Chain
