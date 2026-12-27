import BtcLean.Impl.ISA.RV64.Chain.Step.StepHere

/-!
  # The ranges for the reset of the verdict in Core's chain activation on RV64

  Checked claims:
  * `wipe_place`: during a step the program may use these ranges, and they do not overlap.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell x y : Word} {c k : Nat} {r : Nat → Word}
  {m heap : Memory} {V : ChainView} {R ts bs cs : List (Word × Nat)} {S : StepPoint}

/-- The place of the empty strings. -/
abbrev tempPart (r : Nat → Word) : Word × Nat := (r 2 - 192#64, 72)

/-- The ranges that the program changes when it clears the verdict at `a`. Its texts have the blocks
`ts`. -/
abbrev wipeRanges (r : Nat → Word) (a : Word) (ts : List (Word × Nat)) : List (Word × Nat) :=
  tempPart r :: stepStack r :: (r 14, 1) :: verdictParts a ts

/-- What the program needs to clear the verdict at `a`. The texts have the blocks `bs` and `cs`. -/
structure WipePlace (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (a : Word)
    (bs cs : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The verdict. -/
  object : Owned p.readable p.writable 8 (a, 72)
  /-- The flag. -/
  flag : Owned p.readable p.writable 1 (r 14, 1)
  /-- The ranges are in use. -/
  taken : ∀ q ∈ wipeRanges r a (bs ++ cs), H.Owned heap q.1 q.2
  /-- The verdict is apart from the stack and the flag. -/
  clear : ∀ q ∈ [tempPart r, stepStack r, (r 14, 1)], Apart q (a, 72)
  /-- The flag is apart from the stack. -/
  low : ∀ q ∈ [tempPart r, stepStack r], Apart q (r 14, 1)
  /-- The blocks of the texts are apart from the other ranges. -/
  blocks : ∀ s ∈ bs ++ cs, ∀ q ∈ [tempPart r, stepStack r, (r 14, 1), (a, 72)], Apart q s
  /-- And from each other. -/
  off : ∀ q ∈ bs, ∀ s ∈ cs, Apart q s

/-- The ranges during a step are of this kind. -/
theorem wipe_place (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (here : StepHere p lib H W K A cell r m V R ts x y S heap) (same : S.texts = bs ++ cs)
    (off : ∀ q ∈ bs, ∀ s ∈ cs, Apart q s) : WipePlace p H r A.verdict bs cs heap := by
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := here.run.own s mem
  have extra := here.run.extra
  rw [same] at own extra
  obtain ⟨_, pairs, _⟩ := List.pairwise_append.mp here.off
  simp only [List.pairwise_cons, List.forall_mem_cons] at pairs
  have temp : Part (tempPart r) (highPart r) := .head (by decide)
  have high := own (highPart r) (by simp)
  have byte := own (r 14, 1) (by simp)
  have inside {q : Word × Nat} (mem : q ∈ verdictParts A.verdict (bs ++ cs)) :
      q ∈ stepStack r :: (verdictParts A.verdict (bs ++ cs) ++ nodeParts K S.view S.rest) :=
    .tail _ (List.mem_append_left _ mem)
  have stack : H.Owned heap (stepStack r).1 (stepStack r).2 := here.run.node.owned _ (.head _)
  have clear (q : Word × Nat) (mem : q ∈ verdictParts A.verdict (bs ++ cs)) :
      ∀ s ∈ [tempPart r, stepStack r, (r 14, 1)], Apart s q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((high.2 q (inside mem)).symm).mono temp, (extra q mem).2 _ (.head _),
      (byte.2 q (inside mem)).symm⟩
  refine ⟨here.reason.object, entry.found, ?_, clear _ (.head _), ?_, fun s mem => ?_, off⟩
  · refine List.forall_mem_cons.mpr ⟨used_part high.1 temp, List.forall_mem_cons.mpr ⟨stack,
      List.forall_mem_cons.mpr ⟨byte.1, fun q mem => (extra q mem).1⟩⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨pairs.2.1.2.1.mono temp, byte.2 _ (.head _)⟩
  · have := clear s (.tail _ mem)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at this ⊢
    exact ⟨this.1, this.2.1, this.2.2, here.reason.apart s (same ▸ mem)⟩

end BtcLean.Impl.ISA.RV64.Chain
