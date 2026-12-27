import BtcLean.Impl.ISA.RV64.Chain.Step.StepFork

/-!
  # The pool for disconnected blocks in a step of Core's chain activation on RV64

  Checked claims:
  * `leads_stepPool`: the program creates an empty pool for the transactions of disconnected
    blocks. A function chooses the key of its hash table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell t x y : Word} {c k : Nat}
  {r : Nat → Word} {m : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {post : State → Prop}

/-- The variables of the program: the addresses of the pointers to the block and of the flag for a
failed block, and whether the program has disconnected a block. -/
def StepVars (r : Nat → Word) (z : Word) (heap : Memory) : Prop :=
  readLE heap (r 2 - 400#64) 8 = r 13 ∧ readLE heap (r 2 - 360#64) 8 = r 14 ∧
    readLE heap (r 2 - 408#64) 8 = z

/-- They survive a step that keeps the frame. -/
theorem StepVars.copied {z : Word} {mid heap : Memory} (h : StepVars r z mid)
    (copy : Copy mid heap (r 2 - 432#64) (r 2 - 432#64) 128) : StepVars r z heap := by
  obtain ⟨one, two, three⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact⟩

/-- The registers that keep their values during the step. The old tip is `t`. -/
def StepRegs (K : ChainPlace) (A : StepPlace) (r : Nat → Word) (t : Word) (u : Nat → Word) : Prop :=
  u 2 = r 2 - 432#64 ∧ u 9 = K.state ∧ u 21 = A.verdict ∧ u 22 = A.most ∧ u 23 = A.pool ∧
    u 24 = A.trace ∧ u 25 = t ∧ Keeps [3, 4] u r

/-- The ranges of the program at the start. -/
private abbrev startOwn (r : Nat → Word) : List (Word × Nat) := poolPart r :: stepOwn r []

/-- The own ranges do not overlap. -/
private theorem start_apart (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y) :
    (startOwn r).Pairwise Apart := by
  have one (q : Word × Nat) (part : Part q (stepWhole r)) :
      Apart q (r 13, 16) ∧ Apart q (r 14, 1) :=
    ⟨((entry.own _ (.head _)).2 _ (.head _)).mono part,
      ((entry.own _ (.tail _ (.head _))).2 _ (.head _)).mono part⟩
  have low := one (slotPart r) (by region)
  have mid := one (poolPart r) (by region)
  have high := one (highPart r) (by region)
  simp only [stepOwn, List.nil_append, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨by region, by region, mid.1, mid.2⟩, ⟨by region, low.1, low.2⟩, ⟨high.1, high.2⟩,
    entry.off⟩

/-- The node and the ranges at the start. -/
private theorem start_run (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y) :
    NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V R
      (verdictParts A.verdict ts) (startOwn r) [] 0 m := by
  have whole := entry.node.owned _ (.head _)
  have below := entry.node.below
  have part : Part (stepStack r) (stepWhole r) := .head (by decide)
  have inner (q : Word × Nat) (inside : Part q (stepWhole r)) (gap : Apart (stepStack r) q) :
      H.Owned m q.1 q.2 ∧ ∀ s ∈ stepStack r :: (verdictParts A.verdict ts ++ nodeParts K V R),
        Apart s q := by
    refine ⟨used_part whole inside, List.forall_mem_cons.mpr ⟨gap, fun s mem => ?_⟩⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact ((entry.extra s mem).2 _ (.head _)).symm.mono_right inside
    · exact (below s mem).symm.mono_right inside
  refine .start (entry.node.shift (used_part whole part) fun q mem => (below q mem).mono part)
    (fun q mem => ⟨(entry.extra q mem).1, List.forall_mem_cons.mpr
      ⟨((entry.extra q mem).2 _ (.head _)).mono part, fun s other =>
        (entry.extra q mem).2 s (.tail _ other)⟩⟩) ?_ fun q mem => ⟨q, .tail _ (.tail _ mem), .refl⟩
  refine List.forall_mem_cons.mpr ⟨inner _ (by region) (by region), List.forall_mem_cons.mpr
    ⟨inner _ (by region) (by region), List.forall_mem_cons.mpr ⟨inner _ (by region) (by region),
      fun q mem => ⟨(entry.own q mem).1, List.forall_mem_cons.mpr
        ⟨((entry.own q mem).2 _ (.head _)).mono part, fun s other =>
          (entry.own q mem).2 s (.tail _ other)⟩⟩⟩⟩⟩

/-- The part of the pool that the function for the key gets. -/
private abbrev keyPart (r : Nat → Word) : Word × Nat := (r 2 - 264#64, 16)

/-- The ranges of the program while the function for the key runs. -/
private abbrev keyOwn (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 304#64, 40) :: (r 2 - 248#64, 56) :: stepOwn r []

/-- The state behind the choice of the key. -/
private structure Keyed (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (cell : Word) (c : Nat) (r : Nat → Word) (m : Memory)
    (k : Nat) (V : ChainView) (R ts : List (Word × Nat)) (x y : Word) (V' : ChainView)
    (R' : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The saved registers. -/
  saved : SelectSaved p lib cell r heap
  /-- The node. -/
  run : NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R'
    (verdictParts A.verdict ts) (startOwn r) [] c heap
  /-- The chain selection has not changed. -/
  calm : Calm K V V'
  /-- The verdict. -/
  reason : VerdictAt p H A.verdict 0#64 0#64 ts heap
  /-- The pointers of the caller. -/
  pair : readLE heap (r 13) 8 = x ∧ readLE heap (r 13 + 8#64) 8 = y
  /-- The flag for a failed block. -/
  flag : readLE heap (r 14) 1 = readLE m (r 14) 1
  /-- The variables. -/
  slots : readLE heap (r 2 - 400#64) 8 = r 13 ∧ readLE heap (r 2 - 360#64) 8 = r 14
  /-- The front of the pool. -/
  front : readLE heap (r 2 - 304#64) 8 = 0#64 ∧ readLE heap (r 2 - 296#64) 8 = 20000000#64 ∧
    readLE heap (r 2 - 288#64) 8 = r 2 - 288#64 ∧ readLE heap (r 2 - 280#64) 8 = r 2 - 288#64 ∧
      readLE heap (r 2 - 272#64) 8 = 0#64

/-- The pool consists of three parts. -/
private theorem pool_cover {A : List (Word × Nat)} (one : (r 2 - 304#64, 40) ∈ A)
    (two : keyPart r ∈ A) (three : (r 2 - 248#64, 56) ∈ A) : Covered A (poolPart r) := by
  intro x hit
  have shift (a b : Word) : x - (r 2 - a) = x - (r 2 - 304#64) - (304#64 - a) := by
    ring
  have small : (x - (r 2 - 304#64)).toNat < 112 := hit
  rcases Nat.lt_or_ge (x - (r 2 - 304#64)).toNat 40 with low | high
  · exact ⟨_, one, low⟩
  rcases Nat.lt_or_ge (x - (r 2 - 304#64)).toNat 56 with low' | high'
  · refine ⟨_, two, ?_⟩
    rw [Hits, shift _ 0#64, BitVec.toNat_sub]
    simp only [BitVec.reduceSub, BitVec.reduceToNat]
    omega
  · refine ⟨_, three, ?_⟩
    rw [Hits, shift _ 0#64, BitVec.toNat_sub]
    simp only [BitVec.reduceSub, BitVec.reduceToNat]
    omega

/-- The program lends the place of the key. -/
private theorem key_lend {R' : List (Word × Nat)} {V' : ChainView} {heap : Memory} {n : Nat}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (run : NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R'
      (verdictParts A.verdict ts) (startOwn r) [] n heap) :
    NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R' [keyPart r]
      (verdictParts A.verdict ts ++ keyOwn r) (verdictParts A.verdict ts) n heap := by
  have inside : Part (keyPart r) (poolPart r) := by region
  have pool : poolPart r ∈ verdictParts A.verdict ts ++ startOwn r :=
    List.mem_append_right _ (.head _)
  refine run.trade (List.forall_mem_singleton.mpr (.part pool inside)) (List.forall_mem_append.mpr
    ⟨fun q mem => ⟨.part (List.mem_append_left _ mem) .refl, List.forall_mem_singleton.mpr
      (((run.own _ (.head _)).2 q (.tail _ (List.mem_append_left _ mem))).symm.mono inside)⟩,
      List.forall_mem_cons.mpr ⟨⟨.part pool (by region), List.forall_mem_singleton.mpr
        (by region)⟩, List.forall_mem_cons.mpr ⟨⟨.part pool (by region),
          List.forall_mem_singleton.mpr (by region)⟩, fun q mem => ⟨.part (List.mem_append_right _
          (.tail _ mem)) .refl, List.forall_mem_singleton.mpr ?_⟩⟩⟩⟩)
    (List.forall_mem_append.mpr ⟨fun q mem => .part (List.mem_append_right _ mem) .refl,
      List.forall_mem_singleton.mpr (.part (s := stepWhole r) (List.mem_append_left _ (.head _))
        (by region))⟩)
  exact ((List.pairwise_cons.mp (start_apart entry)).1 q mem).mono inside

/-- It gets the place back. -/
private theorem key_back {R' : List (Word × Nat)} {V' : ChainView} {heap : Memory} {n : Nat}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (run : NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R' [keyPart r]
      (verdictParts A.verdict ts ++ keyOwn r) (verdictParts A.verdict ts) n heap) :
    NodeRun p H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R'
      (verdictParts A.verdict ts) (startOwn r) [] n heap := by
  have mine (q : Word × Nat) (mem : q ∈ keyOwn r) :
      q ∈ [keyPart r] ++ (verdictParts A.verdict ts ++ keyOwn r) :=
    List.mem_append_right _ (List.mem_append_right _ mem)
  refine run.trade (fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl)
    (fun q mem => ⟨?_, fun s other => ((start_run entry).own q mem).2 s
      (.tail _ (List.mem_append_left _ other))⟩) fun q mem => .part (List.mem_append_right _
        (List.mem_append_left _ mem)) .refl
  rcases List.mem_cons.mp mem with rfl | mem
  · exact pool_cover (mine _ (.head _)) (.head _) (mine _ (.tail _ (.head _)))
  · exact .part (mine q (.tail _ (.tail _ mem))) .refl

/-- The function for the key. -/
private theorem key_call {w : Nat → Word} {fin : Memory}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y) (regs : OpenRegs K A r t w)
    (w1 : w 1 = coreRV64ActivateStepBase + 120#64) (w10 : w 10 = r 2 - 264#64)
    (room : ∃ j, H.room m (j + c))
    (here : Keyed p lib H W K A cell 0 r m k V R ts x y V R fin)
    (next : ∀ q out V' R', OpenRegs K A r t q → q 8 = w 8 →
      Keyed p lib H W K A cell c r m k V R ts x y V' R' out →
        Leads p lib ⟨coreRV64ActivateStepBase + 120#64, q, out⟩ post) :
    Leads p lib ⟨6399108#64, w, fin⟩ post := by
  obtain ⟨w2, w9, w21, w22, w24, w25, kept⟩ := regs
  obtain ⟨saved, run, _, reason, pair, flag, slots, front⟩ := here
  have stack := entry.stack
  have lent := key_lend entry run
  have same := callee_stack w2
  have ready : CallReady p H W K m c 1048576 ⟨k, false, 0⟩ V R [(w 10, 16)] w fin := by
    rw [w10]
    exact ⟨lent.later, by rw [w1]; decide, same ▸ by region, same ▸ lent.node, same ▸ lent.extra,
      lent.left (k := c) (room.imp fun j all => by rwa [Nat.zero_add])⟩
  refine leads_handed (entry.calls.keys ready (by rw [w10]; region)) saved.1.keep
    fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same' => ?_
  obtain ⟨rfl, calm, rfl⟩ := step.out
  rw [w10] at step
  obtain ⟨back, copies⟩ := lent.call step same' same step_deep
  have run := key_back entry back
  rw [Nat.zero_add] at run
  have mine (q : Word × Nat) (mem : q ∈ keyOwn r) := copies q (List.mem_append_right _ mem)
  have high : Copy fin out (r 2 - 192#64) (r 2 - 192#64) 192 := mine (highPart r) (by simp)
  have low : Copy fin out (r 2 - 432#64) (r 2 - 432#64) 128 := mine (slotPart r) (by simp)
  have given : Copy fin out (r 13) (r 13) 16 := mine (r 13, 16) (by simp)
  have byte : Copy fin out (r 14) (r 14) 1 := mine (r 14, 1) (by simp)
  have head : Copy fin out (r 2 - 304#64) (r 2 - 304#64) 40 := mine _ (.head _)
  obtain ⟨one, two⟩ := pair
  obtain ⟨slot20, slot48⟩ := slots
  obtain ⟨usage, limit, first, last, size⟩ := front
  rw [w1]
  refine next q out V' R' ⟨q2.trans w2, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩ (by rv_fact) ⟨saved.copied same' (copy_part (q := (r 2 - 120#64, 120))
      (s := highPart r) high (by region)), run, calm, reason.moved step.moved
        (lent.own (A.verdict, 72) (.head _)).1 fun q mem s other => ?_, ⟨by rv_fact, by rv_fact⟩,
          by rv_fact, ⟨by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
            by rv_fact⟩
  rw [same] at other
  exact (lent.own q (List.mem_append_left _ mem)).2 s other

/-- The choice of the key for the pool. -/
private theorem open_key {u : Nat → Word} {heap : Memory}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y) (regs : OpenRegs K A r t u)
    (opened : Opened p lib cell r m heap) (room : ∃ j, H.room m (j + c))
    (next : ∀ q out V' R', OpenRegs K A r t q → q 8 = u 10 →
      Keyed p lib H W K A cell c r m k V R ts x y V' R' out →
        Leads p lib ⟨coreRV64ActivateStepBase + 120#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 86#64, u, heap⟩ post := by
  obtain ⟨saved, later, stores, slot20, slot48⟩ := opened
  obtain ⟨u2, u9, u21, u22, u24, u25, kept⟩ := regs
  have stack := entry.stack
  have ⟨host, _⟩ := saved
  have keep := host.keep
  have code' := (entry.act.frozen later) .activateStep
  have front : Part (r 2 - 304#64, 40) (poolPart r) := .head (by decide)
  rv_run code' 120
  refine leads_pause (known := fun fin => Changes [poolPart r] heap fin ∧
      (readLE fin (r 2 - 400#64) 8 = r 13 ∧ readLE fin (r 2 - 360#64) 8 = r 14) ∧
      readLE fin (r 2 - 304#64) 8 = 0#64 ∧ readLE fin (r 2 - 296#64) 8 = 20000000#64 ∧
      readLE fin (r 2 - 288#64) 8 = r 2 - 288#64 ∧ readLE fin (r 2 - 280#64) 8 = r 2 - 288#64 ∧
      readLE fin (r 2 - 272#64) 8 = 0#64) ⟨by region, ⟨by rv_fact, by rv_fact⟩, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨step, slots, usage, limit, first, last, size⟩
  have write : Span p.writable (r 2 - 304#64) 112 := by region
  have same : Frozen p heap fin := changes_frozen step (List.forall_mem_singleton.mpr write)
  have total : Changes [slotPart r, highPart r, stepStack r, poolPart r] m fin :=
    (stores.mono (by simp)).trans (step.mono (by simp))
  have one : Part (slotPart r) (stepWhole r) := by region
  have two : Part (highPart r) (stepWhole r) := by region
  have three : Part (stepStack r) (stepWhole r) := by region
  have four : Part (poolPart r) (stepWhole r) := by region
  have later : Later p m fin := changes_frozen total (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, write⟩)
  have whole := entry.node.owned _ (.head _)
  have all : Since H [] [slotPart r, highPart r, stepStack r, poolPart r] 0 m fin := by
    refine .changes total ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part whole one, used_part whole two, used_part whole three, used_part whole four⟩
  have wide {q : Word × Nat} (part : Part q (stepWhole r)) :
      ∃ s ∈ stepRanges r K A V R ts, Part q s := ⟨_, .head _, part⟩
  have start := start_run entry
  have run := start.aside (X := startOwn r) (Y := []) all later step_deep (by simp) (by
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨.inr ⟨slotPart r, by simp, .refl, .inl (wide one)⟩,
      .inr ⟨highPart r, by simp, .refl, .inl (wide two)⟩, .inl .refl,
      .inr ⟨poolPart r, .head _, .refl, .inl (wide four)⟩⟩) (by simp)
        (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem
  have verdict (q : Word × Nat) (mem : q ∈ startOwn r) : Apart q (A.verdict, 72) :=
    ((start.own q mem).2 _ (.tail _ (List.mem_append_left _ (.head _)))).symm
  have reason := entry.reason.since all (entry.extra _ (.head _)).1 (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨verdict _ (by simp), verdict _ (by simp),
      ((entry.extra (A.verdict, 72) (.head _)).2 _ (.head _)).mono three, verdict _ (.head _)⟩)
  have pairs := List.pairwise_cons.mp (start_apart entry)
  have given : Copy m fin (r 13) (r 13) 16 := changes_copy total (by
    have rest := pairs.2
    simp only [stepOwn, List.nil_append, List.pairwise_cons, List.forall_mem_cons] at rest
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rest.1.2.1, rest.2.1.1, ((entry.own _ (.head _)).2 _ (.head _)).mono three,
      pairs.1 _ (by simp)⟩)
  have byte : Copy m fin (r 14) (r 14) 1 := changes_copy total (by
    have rest := pairs.2
    simp only [stepOwn, List.nil_append, List.pairwise_cons, List.forall_mem_cons] at rest
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rest.1.2.2.1, rest.2.1.2.1,
      ((entry.own _ (.tail _ (.head _))).2 _ (.head _)).mono three, pairs.1 _ (by simp)⟩)
  obtain ⟨pair, pair'⟩ := entry.pair
  exact key_call entry ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩ (by rv_fact; rfl) (by rv_fact) room
      ⟨saved.copied same (changes_copy step (List.forall_mem_singleton.mpr (by region))), run,
        ⟨rfl, .refl⟩, reason, ⟨by rv_fact, by rv_fact⟩, read_copied byte, slots, usage, limit,
          first, last, size⟩
          fun q out V' R' regs q8 => next q out V' R' regs (q8.trans (by rv_fact))

/-- The rest of the pool. -/
private theorem open_rest {u : Nat → Word} {heap : Memory} {V' : ChainView}
    {R' : List (Word × Nat)} (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (regs : OpenRegs K A r t u)
    (here : Keyed p lib H W K A cell c r m k V R ts x y V' R' heap)
    (next : ∀ q out, StepRegs K A r t q → q 8 = u 8 →
      StepHere p lib H W K A cell r m V R ts x y
        ⟨⟨k, true, 0⟩, V', (A.pool, 112) :: R', 0#64, 0#64, ts, [], c, readLE m (r 14) 1⟩ out →
      StepVars r 0#64 out →
        Leads p lib ⟨coreRV64ActivateStepBase + 154#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 120#64, u, heap⟩ post := by
  obtain ⟨u2, u9, u21, u22, u24, u25, kept⟩ := regs
  obtain ⟨saved, run, calm, reason, pair, flag, slots, front⟩ := here
  have stack := entry.stack
  have ⟨host, _⟩ := saved
  have ⟨⟨oneShown, oneFixed⟩, oneValue⟩ := entry.one
  have one : readLE heap 9401280#64 4 = 1065353216#64 := by
    have := fixed_copy run.later oneFixed
    rv_fact
  have code' := (entry.act.frozen run.later) .activateStep
  rv_run code' 128
  simp only [double, Nat.reduceAdd]
  rv_run code' 154
  simp only [double, Nat.reduceAdd, ↓readPut]
  obtain ⟨usage, limit, first, last, size⟩ := front
  obtain ⟨slot20, slot48⟩ := slots
  refine leads_pause (known := fun out => Changes [(r 2 - 248#64, 56), (r 2 - 408#64, 8)] heap out ∧
    FreshPool (r 2 - 304#64) out ∧ readLE out (r 2 - 400#64) 8 = r 13 ∧
      readLE out (r 2 - 360#64) 8 = r 14 ∧ readLE out (r 2 - 408#64) 8 = 0#64)
        ⟨by region, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by rv_fact; rfl, by rv_fact, by rv_fact⟩, by rv_fact,
            by rv_fact, by rv_fact⟩ fun out ⟨step, fresh, slot20, slot48, zero⟩ => ?_
  refine next _ out ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_, by rv_fact, by rv_fact,
    by rv_keeps⟩ (by rv_fact) ?_ ⟨slot20, slot48, zero⟩
  · rw [entry.pool]
    rv_fact
  have write : Span p.writable (r 2 - 248#64) 56 := by region
  have write' : Span p.writable (r 2 - 408#64) 8 := by region
  have same : Frozen p heap out := changes_frozen step (List.forall_mem_cons.mpr
    ⟨write, List.forall_mem_singleton.mpr write'⟩)
  have tail : Part (r 2 - 248#64, 56) (poolPart r) := by region
  have slot : Part (r 2 - 408#64, 8) (slotPart r) := by region
  have one : Part (slotPart r) (stepWhole r) := by region
  have two : Part (poolPart r) (stepWhole r) := by region
  have since : Since H [] [(r 2 - 248#64, 56), (r 2 - 408#64, 8)] 0 heap out := .changes step
    (List.forall_mem_cons.mpr ⟨used_part (run.own _ (.head _)).1 tail,
      List.forall_mem_singleton.mpr (used_part (run.own (slotPart r) (by simp)).1 slot)⟩)
  have taken := (run.extra (A.verdict, 72) (.head _)).1
  have run := run.aside (X := startOwn r) (Y := []) since same step_deep (by simp)
    (List.forall_mem_cons.mpr ⟨.inr ⟨_, .head _, tail, .inl ⟨_, .head _, two⟩⟩,
      List.forall_mem_singleton.mpr (.inr ⟨slotPart r, by simp, slot, .inl ⟨_, .head _, one⟩⟩)⟩)
        (by simp) (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem
  have pairs := List.pairwise_cons.mp (start_apart entry)
  obtain ⟨own, gap⟩ := run.own _ (.head _)
  have holds := entry.calls.opens run.node (entry.pool ▸ fresh) (by
    rw [entry.pool]
    region) (entry.pool ▸ own) (by
      rw [entry.pool]
      exact fun s mem => gap s ((List.mem_cons.mp mem).elim (fun e => e ▸ .head _) fun mem =>
        .tail _ (List.mem_append_right _ mem)))
  have place : poolPart r = (A.pool, 112) := by rw [entry.pool]
  have gaps {q s : Word × Nat} (mem : q ∈ stepOwn r []) (part : Part s (poolPart r)) :
      Apart s q := (pairs.1 q mem).mono part
  have rest := pairs.2
  simp only [stepOwn, List.nil_append, List.pairwise_cons, List.forall_mem_cons] at rest
  have given : Copy heap out (r 13) (r 13) 16 := changes_copy step (List.forall_mem_cons.mpr
    ⟨gaps (by simp) tail, List.forall_mem_singleton.mpr (rest.1.2.1.mono slot)⟩)
  have byte : Copy heap out (r 14) (r 14) 1 := changes_copy step (List.forall_mem_cons.mpr
    ⟨gaps (by simp) tail, List.forall_mem_singleton.mpr (rest.1.2.2.1.mono slot)⟩)
  obtain ⟨one', two'⟩ := pair
  refine ⟨saved.copied same (changes_copy step (List.forall_mem_cons.mpr ⟨by region,
    List.forall_mem_singleton.mpr (by region)⟩)), ?_, pairs.2, reason.since since
      taken (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩), ⟨by rv_fact,
        by rv_fact⟩, by rv_fact⟩
  · rw [show startOwn r = (A.pool, 112) :: stepOwn r [] by rw [← place]] at run
    exact run.join holds ⟨_, .head _, place ▸ two⟩ (place ▸ pairs.1)
  · exact ((gap _ (.tail _ (List.mem_append_left _ (.head _)))).symm).mono tail
  · exact (((run.own (slotPart r) (by simp)).2 _ (.tail _ (List.mem_append_left _
      (.head _)))).symm).mono slot

/-- The program creates an empty pool for the transactions of disconnected blocks. -/
theorem leads_stepPool {u : Nat → Word} {heap : Memory}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y) (regs : OpenRegs K A r t u)
    (opened : Opened p lib cell r m heap) (room : ∃ j, H.room m (j + c))
    (next : ∀ q out V' R', StepRegs K A r t q → q 8 = u 10 → Calm K V V' →
      StepHere p lib H W K A cell r m V R ts x y
        ⟨⟨k, true, 0⟩, V', (A.pool, 112) :: R', 0#64, 0#64, ts, [], c, readLE m (r 14) 1⟩ out →
      StepVars r 0#64 out →
        Leads p lib ⟨coreRV64ActivateStepBase + 154#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 86#64, u, heap⟩ post :=
  open_key entry regs opened room fun _ _ V' R' regs q8 here =>
    open_rest entry regs here fun q out regs same => next q out V' R' regs (same.trans q8)
      here.calm

end BtcLean.Impl.ISA.RV64.Chain
