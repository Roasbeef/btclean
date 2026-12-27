import BtcLean.Impl.ISA.X86.Chain.Step.StepEnd

/-!
  # The memory after a step of Core's chain activation on x86-64

  Checked claims:
  * `StepHere.done`: after the destructor of the pool, the caller has its ranges back.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of `ActivateBestChainStep` knows after the return. The registers `r` and the
memory `m` are those of the call. The point `S` has the new state of the node, the texts of the
verdict, the flag for a failed block and the cost. -/
structure StepDone (p : Permissions) (H : Heap (UserData p)) (W : NodeRest H) (K : ChainPlace)
    (A : StepPlace) (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView)
    (R ts : List (Word × Nat)) (x y : Word) (S : StepPoint) (heap : Memory) : Prop where
  /-- Only writable bytes have changed. -/
  later : Later (user p) m heap
  /-- The node. The function has returned its references to the block. -/
  node : FullNode (user p) H W K ⟨k, false, S.stage.news⟩ S.view S.rest (stepWhole r) heap
  /-- The verdict is that of a valid block. -/
  reason : VerdictAt (user p) H A.verdict 0#64 0#64 S.texts heap
  /-- The verdict is in use, and it is apart from the stack and the node. -/
  extra : ∀ q ∈ verdictParts A.verdict S.texts,
    H.Owned heap q.1 q.2 ∧ ∀ s ∈ stepWhole r :: nodeParts K S.view S.rest, Apart s q
  /-- So are the pointers and the flag of the caller. -/
  own : ∀ q ∈ [(r 1, 16), (r 8, 1)], H.Owned heap q.1 q.2 ∧
    ∀ s ∈ stepWhole r :: (verdictParts A.verdict S.texts ++ nodeParts K S.view S.rest), Apart s q
  /-- The pointers have not changed. -/
  pair : readLE heap (r 1) 8 = x ∧ readLE heap (r 1 + 8#64) 8 = y
  /-- The flag for a failed block. -/
  flag : readLE heap (r 8) 1 = S.flag
  /-- The changes and the cost. -/
  moved : Moved H (stepRanges r K A V R ts) S.cost m heap
    (verdictParts A.verdict S.texts ++ nodeParts K S.view S.rest)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fs x y : Word} {c k : Nat} {r o q : Nat → Word} {m mid heap : Memory}
  {V V' : ChainView} {R R' E' ts : List (Word × Nat)} {S : StepPoint} {i : Stage}

/-- The four parts of the stack. -/
private abbrev wholeParts (r : Nat → Word) : List (Word × Nat) :=
  [stepStack r, slotPart r, poolPart r, highPart r]

/-- They cover the stack. -/
private theorem whole_cover : Covered (wholeParts r) (stepWhole r) := by
  intro x hit
  have shift (a : Word) : x - (r 4 - a) = x - (r 4 - 1048968#64) - (1048968#64 - a) := by ring
  have small : (x - (r 4 - 1048968#64)).toNat < 1048976 := hit
  rcases Nat.lt_or_ge (x - (r 4 - 1048968#64)).toNat 1048576 with low | high
  · exact ⟨_, .head _, low⟩
  rcases Nat.lt_or_ge (x - (r 4 - 1048968#64)).toNat 1048720 with low' | high'
  · refine ⟨slotPart r, by simp, ?_⟩
    rw [Hits, shift, BitVec.toNat_sub]
    simp only [BitVec.reduceSub, BitVec.reduceToNat]
    omega
  rcases Nat.lt_or_ge (x - (r 4 - 1048968#64)).toNat 1048832 with low'' | high''
  · refine ⟨poolPart r, by simp, ?_⟩
    rw [Hits, shift, BitVec.toNat_sub]
    simp only [BitVec.reduceSub, BitVec.reduceToNat]
    omega
  · refine ⟨highPart r, by simp, ?_⟩
    rw [Hits, shift, BitVec.toNat_sub]
    simp only [BitVec.reduceSub, BitVec.reduceToNat]
    omega

/-- What is apart from the parts is apart from the stack. -/
private theorem whole_apart {q : Word × Nat} (gap : ∀ s ∈ wholeParts r, Apart s q) :
    Apart (stepWhole r) q := fun x hit other =>
  have ⟨s, mem, hit⟩ := whole_cover x hit
  gap s mem x hit other

/-- The destructor of the pool has returned. The caller has its ranges back. -/
theorem StepHere.done (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (place : A.pool = r 4 - 248#64) (blocks : S.blocks = [])
    (valid : S.mode = 0#64 ∧ S.code = 0#64) (stack : o 4 = r 4 - 400#64)
    (step : NodeStep (user p) H W K c 1048576 S.view S.rest [] (stackTop o) mid
      (Rests K ⟨k, false, S.stage.news⟩ S.view [(A.pool, 112)]) q heap i V' R' E')
    (same : Frozen (user p) mid heap) :
    StepSaved p lib fs r m heap ∧ Calm K S.view V' ∧ StepDone p H W K A r m k V R ts x y
      { S with view := V', rest := R', cost := S.cost + c } heap := by
  obtain ⟨rfl, calm, rfl⟩ := step.out
  have wide := h.run.trade (E' := []) (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) (by simp)
    (fun q mem => ⟨.part mem .refl, by simp⟩) fun q mem => .part (List.mem_append_right _
      (by rwa [List.append_nil] at mem)) .refl
  obtain ⟨run, copies⟩ := wide.call step same (callee_top stack) step_deep
  have mine : ∀ q ∈ stepOwn r S.blocks, Copy mid heap q.1 q.1 q.2 := fun q mem =>
    copies q (List.mem_append_right _ mem)
  obtain ⟨saved, pair, flag⟩ := h.kept same mine
  have low := List.pairwise_append.mp h.off |>.2.1
  simp only [List.pairwise_cons, List.forall_mem_cons] at low
  have verdict (q : Word × Nat) (mem : q ∈ verdictParts A.verdict S.texts) :
      q ∈ verdictParts A.verdict S.texts ++ stepOwn r S.blocks := List.mem_append_left _ mem
  have own (q : Word × Nat) (mem : q ∈ stepOwn r S.blocks) :
      q ∈ verdictParts A.verdict S.texts ++ stepOwn r S.blocks := List.mem_append_right _ mem
  have pool : poolPart r ∈ stepStack r :: ([(A.pool, 112)] ++ nodeParts K V' R') := by
    rw [place]
    simp
  have node {s : Word × Nat} (mem : s ∈ nodeParts K V' R') :
      s ∈ stepStack r :: ([(A.pool, 112)] ++ nodeParts K V' R') :=
    .tail _ (List.mem_append_right _ mem)
  have old {q s : Word × Nat} (mem : q ∈ stepOwn r S.blocks)
      (other : s ∈ verdictParts A.verdict S.texts) : Apart s q :=
    (h.run.own q mem).2 s (.tail _ (List.mem_append_left _ other))
  have whole {q : Word × Nat} (one : Apart (stepStack r) q) (two : Apart (slotPart r) q)
      (three : Apart (poolPart r) q) (four : Apart (highPart r) q) : Apart (stepWhole r) q :=
    whole_apart (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨one, two, three, four⟩)
  have slot : slotPart r ∈ stepOwn r S.blocks := by simp
  have high : highPart r ∈ stepOwn r S.blocks := by simp
  have used : H.Owned heap (stepWhole r).1 (stepWhole r).2 := by
    intro j lt
    obtain ⟨s, mem, hit⟩ := whole_cover _ (hits_offset lt)
    refine Heap.Owned.hit (r := s) ?_ hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact run.node.owned _ (.head _)
    · exact (run.own _ (own _ slot)).1
    · have := (run.extra (A.pool, 112) (.head _)).1
      rwa [place] at this
    · exact (run.own _ (own _ high)).1
  have clear (q : Word × Nat) (mem : q ∈ nodeParts K V' R') : Apart (stepWhole r) q :=
    whole (run.node.below q mem) ((run.own _ (own _ slot)).2 q (node mem)).symm
      (by
        have := ((run.extra (A.pool, 112) (.head _)).2 q (.tail _ mem)).symm
        rwa [place] at this) ((run.own _ (own _ high)).2 q (node mem)).symm
  have gone (q : Word × Nat) (mem : q ∈ verdictParts A.verdict S.texts ++ stepOwn r S.blocks) :
      Apart (stepStack r) q ∧ Apart (poolPart r) q := by
    have := (run.own q mem).2
    exact ⟨this _ (.head _), this _ pool⟩
  refine ⟨saved, calm, run.later, run.node.shift used clear, ?_, fun q mem => ?_, fun q mem => ?_,
    pair, flag, ?_⟩
  · obtain ⟨one, two⟩ := valid
    have reason := h.reason
    rw [one, two] at reason
    refine reason.moved step.moved (h.run.extra _ (.head _)).1 fun q mem s other => ?_
    rw [callee_top stack] at other
    exact (h.run.extra q mem).2 s (by simpa using other)
  · obtain ⟨one, two⟩ := gone q (verdict q mem)
    exact ⟨(run.own q (verdict q mem)).1, List.forall_mem_cons.mpr ⟨whole one (old slot mem).symm
      two (old high mem).symm, fun s other => (run.own q (verdict q mem)).2 s (node other)⟩⟩
  · have inside : q ∈ stepOwn r S.blocks := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp
    have off : Apart (slotPart r) q ∧ Apart (highPart r) q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨low.1.2.1, low.2.1.1⟩
      · exact ⟨low.1.2.2.1, low.2.1.2.1⟩
    obtain ⟨one, two⟩ := gone q (own q inside)
    exact ⟨(run.own q (own q inside)).1, List.forall_mem_cons.mpr ⟨whole one off.1 two off.2,
      List.forall_mem_append.mpr ⟨fun s other => old inside other, fun s other =>
        (run.own q (own q inside)).2 s (node other)⟩⟩⟩
  · refine run.moved.owns fun q mem => ⟨q, ?_, .refl⟩
    rw [blocks, List.nil_append]
    exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ mem) fun mem =>
      List.mem_append_right _ (List.mem_append_right _ mem)

end BtcLean.Impl.ISA.X86.Chain
