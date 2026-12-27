import BtcLean.Impl.ISA.RV64.Chain.Active.EntryVector
import BtcLean.Impl.ISA.RV64.Chain.Step.Advanced
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPool

/-!
  # The state while a step of Core's chain activation connects blocks on RV64

  The program lists some entries of the branch in a vector, and then it connects their blocks.

  Checked claims:
  * `EntryVector.moved`: the vector survives a call of a function that owns other memory.
  * `EntryVector.pushed`: the vector after the store of one more entry.
  * `Climbing.renew`: the state after a change of the vector.
  * `Climbing.vary`: the state survives new values of some variables.
  * `Climbing.called`: the state after the call of a function that needs only the stack.
  * `Climbing.clear`: the state after the program has emptied the vector.
  * `Climbing.push`: the state after the store of one more entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell t x y b e : Word}
  {a c k n cap bound : Nat} {r u : Nat → Word} {m mid heap : Memory} {V : ChainView}
  {R ts rs news : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint}

/-- The vector survives a call of a function that owns other memory. -/
theorem EntryVector.moved (h : EntryVector p H e b cap xs m) (step : Moved H rs c m heap news)
    (one : ∀ q ∈ rs, Apart q (e, 24)) (two : ∀ q ∈ rs, Apart q (b, 8 * cap)) :
    EntryVector p H e b cap xs heap := by
  have object := step.copy h.taken one
  have block := step.copy h.block two
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := h
  exact ⟨own, step.owned taken one, by rv_fact, by rv_fact, by rv_fact, fit, small, array,
    live.imp id fun ⟨pos, nonzero, live⟩ => ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live
      two⟩, gap, items.copied (copy_head block (by omega))⟩

/-- The vector after the store of one more entry. -/
theorem EntryVector.pushed {v : Word} (h : EntryVector p H e b cap xs m) (space : xs.length < cap)
    (stores : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8), (e + 8#64, 8)] m heap)
    (value : readLE heap (b + BitVec.ofNat 64 (8 * xs.length)) 8 = v)
    (last' : readLE heap (e + 8#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + 1))) :
    EntryVector p H e b cap (xs ++ [v]) heap := by
  have taken := h.block
  obtain ⟨own, object, first, last, edge, fit, small, array, live, gap, items⟩ := h
  have small' : 8 * cap < 2 ^ 63 := by unfold largeLimit at small; omega
  have cell : Part (b + BitVec.ofNat 64 (8 * xs.length), 8) (b, 8 * cap) := part_slice (by omega)
  have field : Part (e + 8#64, 8) (e, 24) := by region
  have step : Since H [] [(b, 8 * cap), (e, 24)] 0 m heap := by
    refine .changes (stores.parts ?_) ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨⟨_, .head _, cell⟩, ⟨_, .tail _ (.head _), field⟩⟩
    · exact ⟨taken, object⟩
  have old (i : Nat) (less : i < xs.length) : Copy m heap (b + BitVec.ofNat 64 (8 * i))
      (b + BitVec.ofNat 64 (8 * i)) 8 := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨slice_apart (by omega) (by omega),
      (gap.mono field).mono_right (part_slice (by omega))⟩)
  have away {o : Word} (part : Part (o, 8) (e, 24)) (off : Apart (e + 8#64, 8) (o, 8)) :
      Copy m heap o o 8 := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(gap.symm.mono cell).mono_right part, off⟩)
  have one := away (o := e) (by region) (by region)
  have two := away (o := e + 16#64) (by region) (by region)
  refine ⟨own, step.owned object, by rv_fact, ?_, by rv_fact, ?_, small, array, live.imp id ?_, gap,
    fun i v' item => ?_⟩
  · rw [last', List.length_append, List.length_singleton]
  · rw [List.length_append, List.length_singleton]
    exact space
  · rintro ⟨pos, nonzero, live⟩
    exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩
  · rcases Nat.lt_or_ge i xs.length with less | more
    · rw [List.getElem?_append_left less] at item
      exact (read_copied (old i less)).trans (items i v' item)
    · rw [List.getElem?_append_right more, List.getElem?_singleton] at item
      split_ifs at item with same
      rw [show i = xs.length by omega, value]
      exact Option.some.inj item

/-- The block of a vector with room for `cap` entries. -/
def vectorBlocks (b : Word) (cap : Nat) : List (Word × Nat) :=
  if cap = 0 then [] else [(b, 8 * cap)]

/-- What is apart from the blocks of the list is apart from the room for the entries. -/
theorem vector_apart {q : Word × Nat} (h : ∀ s ∈ vectorBlocks b cap, Apart q s) :
    Apart q (b, 8 * cap) := by
  rw [vectorBlocks] at h
  split_ifs at h with none
  · subst none
    exact fun x _ hit => absurd hit (Nat.not_lt_zero _)
  · exact h _ (.head _)

/-- The active chain has the first `n` entries of the branch `bs`. The old tip is `t`. The vector
has the entries `xs` and room for `cap` entries in the block at `b`. -/
structure Climbing (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (S : StepPoint) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The memory. -/
  here : StepHere p lib H W K A cell r m V R ts x y S heap
  /-- The registers. -/
  regs : StepRegs K A r t u
  /-- The addresses of two temporary pointers and of the work of the old tip. -/
  fixed : readLE heap (r 2 - 432#64) 8 = r 2 - 344#64 ∧ readLE heap (r 2 - 424#64) 8 = t + 40#64
  /-- The other variables. -/
  vars : ∃ z, StepVars r z heap
  /-- The node has the pool. -/
  stage : S.stage = ⟨k, true⟩
  /-- The verdict is that of a valid block. -/
  valid : S.mode = 0#64 ∧ S.code = 0#64
  /-- The vector. -/
  vector : EntryVector p H (r 2 - 328#64) b cap xs heap
  /-- The program has the block of the vector. -/
  blocks : S.blocks = vectorBlocks b cap
  /-- The active chain is on its way along the branch. -/
  advanced : Advanced K bs fits V a n none S.view
  /-- The cost. -/
  cost : S.cost ≤ bound

/-- The state after a change of the vector. -/
theorem Climbing.renew {q : Nat → Word} {b' : Word} {cap' d : Nat} {xs' : List Word}
    {S' : StepPoint}
    (h : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u mid)
    (here : StepHere p lib H W K A cell r m V R ts x y S' heap)
    (same : S'.stage = S.stage ∧ S'.view = S.view ∧ S'.mode = S.mode ∧ S'.code = S.code)
    (copies : ∀ s ∈ [(r 2 - 432#64, 16), (r 2 - 408#64, 16), (r 2 - 360#64, 8)],
      Copy mid heap s.1 s.1 s.2) (regs : StepRegs K A r t q)
    (vector : EntryVector p H (r 2 - 328#64) b' cap' xs' heap)
    (blocks : S'.blocks = vectorBlocks b' cap') (cost : S'.cost ≤ d) :
    Climbing p lib H W K A fits cell r m k V R ts x y t bs a n d b' cap' xs' S' q heap := by
  obtain ⟨_, _, ⟨one, two⟩, ⟨z, slot20, slot48, slot18⟩, stage, ⟨mode, code⟩, _, _, advanced, _⟩ :=
    h
  obtain ⟨stage', view, mode', code'⟩ := same
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at copies
  obtain ⟨front, middle, back⟩ := copies
  exact ⟨here, regs, ⟨by rv_fact, by rv_fact⟩, ⟨z, by rv_fact, by rv_fact, by rv_fact⟩,
    stage'.trans stage, ⟨mode'.trans mode, code'.trans code⟩, vector, blocks, view ▸ advanced, cost⟩

/-- The variables that the program uses for a short time: the height of the last entry of the
list, two spilled registers and two temporary pointers. -/
abbrev briefParts (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 416#64, 8), (r 2 - 384#64, 16), (r 2 - 344#64, 16)]

/-- These variables are apart from the variables that last. -/
private theorem brief_apart : ∀ s ∈ [(r 2 - 432#64, 16), (r 2 - 408#64, 16), (r 2 - 360#64, 8)],
    ∀ q ∈ (r 2 - 320#64, 8) :: briefParts r, Apart q s := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by region, by region, by region, by region⟩, ⟨by region, by region, by region, by region⟩,
    by region, by region, by region, by region⟩

/-- They are variables. -/
private theorem brief_inside : ∀ q ∈ (r 2 - 320#64, 8) :: briefParts r, Part q (slotPart r) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by region, by region, by region, by region⟩

/-- The variables are apart from the block of the vector. -/
theorem Climbing.object
    (h : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u mid) :
    Apart (slotPart r) (b, 8 * cap) := vector_apart fun s mem => by
  rw [← h.blocks] at mem
  exact ((List.pairwise_append.mp h.here.off).2.2 s mem (slotPart r) (by simp)).symm

/-- The state survives new values of these variables and of the other registers. -/
theorem Climbing.vary {q : Nat → Word}
    (h : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : Owned p.readable p.writable 16 (stepWhole r)) (step : Changes (briefParts r) mid heap)
    (regs : StepRegs K A r t q) :
    Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S q heap := by
  have inside (q : Word × Nat) (mem : q ∈ briefParts r) := brief_inside q (.tail _ mem)
  have own := (h.here.run.own (slotPart r) (by simp)).1
  refine h.renew (h.here.stored stack step inside) ⟨rfl, rfl, rfl, rfl⟩ (fun s mem =>
    changes_copy step fun q brief => brief_apart s mem q (.tail _ brief)) regs (h.vector.past
      (.changes step fun q mem => used_part own (inside q mem)) ?_ (fun q mem =>
        h.object.mono (inside q mem)) (by simp)) h.blocks h.cost
  simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨by region, by region, by region⟩

/-- A function that needs only the stack has returned. -/
theorem Climbing.called {q : Nat → Word} {d : Nat}
    (h : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u mid)
    (step : Since H [] rs d mid heap) (same : Frozen p mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r)) (regs : StepRegs K A r t q) :
    Climbing p lib H W K A fits cell r m k V R ts x y t bs a n (bound + d) b cap xs
      { S with cost := S.cost + d } q heap := by
  have own := (h.here.run.own (slotPart r) (by simp)).1
  have off (q : Word × Nat) (mem : q ∈ rs) : Apart q (slotPart r) :=
    (show Apart (stepStack r) (slotPart r) by region).mono (inside q mem)
  have still : Copy mid heap (r 2 - 432#64) (r 2 - 432#64) 128 := step.copy own off
  have slots {s : Word × Nat} (part : Part s (slotPart r)) : Copy mid heap s.1 s.1 s.2 :=
    copy_part still part
  refine h.renew (h.here.aside step same fun q mem => .inl (inside q mem)) ⟨rfl, rfl, rfl, rfl⟩ ?_
    regs (h.vector.past step (fun q mem => (off q mem).mono_right (by region)) (fun q mem => ?_)
      (by simp)) h.blocks (Nat.add_le_add_right h.cost d)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨slots (s := (r 2 - 432#64, 16)) (by region), slots (s := (r 2 - 408#64, 16)) (by region),
      slots (s := (r 2 - 360#64, 8)) (by region)⟩
  · refine vector_apart fun s own => ?_
    rw [← h.blocks] at own
    exact ((h.here.run.own s (List.mem_append_left _ own)).2 _ (.head _)).mono (inside q mem)

/-- The program has emptied the vector. -/
theorem Climbing.clear {q : Nat → Word}
    (h : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : Owned p.readable p.writable 16 (stepWhole r))
    (step : Changes ((r 2 - 320#64, 8) :: briefParts r) mid heap)
    (value : readLE heap (r 2 - 320#64) 8 = b) (regs : StepRegs K A r t q) :
    Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S q heap := by
  have own := (h.here.run.own (slotPart r) (by simp)).1
  have since : Since H [] ((r 2 - 320#64, 8) :: briefParts r) 0 mid heap :=
    .changes step fun q mem => used_part own (brief_inside q mem)
  have first : Copy mid heap (r 2 - 328#64) (r 2 - 328#64) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, by region⟩)
  have edge : Copy mid heap (r 2 - 312#64) (r 2 - 312#64) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, by region⟩)
  have vector := h.vector
  refine h.renew (h.here.stored stack step brief_inside) ⟨rfl, rfl, rfl, rfl⟩ (fun s mem =>
    changes_copy step (brief_apart s mem)) regs ⟨vector.object, since.owned vector.taken, ?_, ?_,
      ?_, Nat.zero_le _, vector.small, vector.own, vector.live.imp id fun ⟨pos, nonzero, live⟩ =>
        ⟨pos, nonzero, since.blocks _ _ (by omega) nonzero live (by simp)⟩, vector.gap,
          fun i e item => by simp at item⟩ h.blocks h.cost
  · exact (read_copied first).trans vector.first
  · rw [List.length_nil]
    rv_fact
  · have old := vector.edge
    rv_fact

/-- The place of the end pointer of the vector. -/
private theorem field_place (e : Word) : e - 320#64 = e - 328#64 + 8#64 := by bv_decide

/-- The program has stored one more entry. -/
theorem Climbing.push {q : Nat → Word} {v : Word}
    (h : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u mid)
    (stack : Owned p.readable p.writable 16 (stepWhole r)) (space : xs.length < cap)
    (step : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8), (r 2 - 320#64, 8)] mid heap)
    (value : readLE heap (b + BitVec.ofNat 64 (8 * xs.length)) 8 = v)
    (last : readLE heap (r 2 - 320#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + 1)))
    (regs : StepRegs K A r t q) :
    Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap (xs ++ [v]) S q
      heap := by
  have vector := h.vector
  have own := (h.here.run.own (slotPart r) (by simp)).1
  have object := h.object
  have cell : Part (b + BitVec.ofNat 64 (8 * xs.length), 8) (b, 8 * cap) := part_slice (by omega)
  have field : Part (r 2 - 320#64, 8) (slotPart r) := by region
  have mine : (b, 8 * cap) ∈ S.blocks := by
    rw [h.blocks, vectorBlocks, ite_eq_right (by omega)]
    exact .head _
  have since : Since H [] [(b + BitVec.ofNat 64 (8 * xs.length), 8), (r 2 - 320#64, 8)] 0 mid
      heap := by
    refine .changes step ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part vector.block cell, used_part own field⟩
  have same : Frozen p mid heap := changes_frozen step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(vector.cell space).write, by region⟩)
  have at_ : r 2 - 320#64 = r 2 - 328#64 + 8#64 := field_place _
  refine h.renew (h.here.aside since same ?_) ⟨rfl, rfl, rfl, rfl⟩ (fun s mem =>
    changes_copy step ?_) regs (vector.pushed space (by rwa [at_] at step) value
      (by rwa [at_] at last)) h.blocks h.cost
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr (.inr (.inr ⟨_, mine, cell⟩)), .inr (.inl field)⟩
  · have inside : Part s (slotPart r) := by
      revert s
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(object.symm.mono cell).mono_right inside, brief_apart s mem _ (.head _)⟩

end BtcLean.Impl.ISA.RV64.Chain
