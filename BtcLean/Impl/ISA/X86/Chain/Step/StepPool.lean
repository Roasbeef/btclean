import BtcLean.Impl.ISA.X86.Chain.Step.StepFork

/-!
  # The pool for disconnected blocks in a step of Core's chain activation on x86-64

  Checked claims:
  * `leads_stepPool`: the program creates an empty pool for the transactions of disconnected
    blocks. A function chooses the key of its hash table.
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
  {post : State → Prop}

/-- The variables of the program: the arguments, the address of the pool, and whether the program
has disconnected a block. -/
def StepVars (A : StepPlace) (r : Nat → Word) (z : Word) (heap : Memory) : Prop :=
  StepSlots A r heap ∧ readLE heap (r 4 - 368#64) 8 = A.pool ∧ readLE heap (r 4 - 313#64) 1 = z

/-- The arguments survive a step that keeps the frame. -/
theorem StepSlots.copied {mid heap : Memory} (h : StepSlots A r mid)
    (copy : Copy mid heap (r 4 - 392#64) (r 4 - 392#64) 144) : StepSlots A r heap := by
  obtain ⟨one, two, three, four, five⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩

/-- So do the variables. -/
theorem StepVars.copied {z : Word} {mid heap : Memory} (h : StepVars A r z mid)
    (copy : Copy mid heap (r 4 - 392#64) (r 4 - 392#64) 144) : StepVars A r z heap := by
  obtain ⟨slots, pool, last⟩ := h
  exact ⟨slots.copied copy, by x_fact, by x_fact⟩

/-- The ranges of the program at the start. -/
private abbrev startOwn (r : Nat → Word) : List (Word × Nat) := poolPart r :: stepOwn r []

/-- The own ranges do not overlap. -/
private theorem start_apart (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y) :
    (startOwn r).Pairwise Apart := by
  have one (q : Word × Nat) (part : Part q (stepWhole r)) :
      Apart q (r 1, 16) ∧ Apart q (r 8, 1) :=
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
private theorem start_run (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y) :
    NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V R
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
private abbrev keyPart (r : Nat → Word) : Word × Nat := (r 4 - 208#64, 16)

/-- The ranges of the program while the function for the key runs. -/
private abbrev keyOwn (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 248#64, 40) :: (r 4 - 192#64, 56) :: stepOwn r []

/-- The state behind the choice of the key. -/
private structure Keyed (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fs : Word) (c : Nat) (r : Nat → Word) (m : Memory)
    (k : Nat) (V : ChainView) (R ts : List (Word × Nat)) (x y : Word) (V' : ChainView)
    (R' : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The saved registers. -/
  saved : StepSaved p lib fs r m heap
  /-- The node. -/
  run : NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R'
    (verdictParts A.verdict ts) (startOwn r) [] c heap
  /-- The chain selection has not changed. -/
  calm : Calm K V V'
  /-- The verdict. -/
  reason : VerdictAt (user p) H A.verdict 0#64 0#64 ts heap
  /-- The pointers of the caller. -/
  pair : readLE heap (r 1) 8 = x ∧ readLE heap (r 1 + 8#64) 8 = y
  /-- The flag for a failed block. -/
  flag : readLE heap (r 8) 1 = readLE m (r 8) 1
  /-- The variables. -/
  slots : StepSlots A r heap
  /-- The front of the pool. -/
  front : readLE heap (r 4 - 248#64) 8 = 0#64 ∧ readLE heap (r 4 - 240#64) 8 = 20000000#64 ∧
    readLE heap (r 4 - 232#64) 8 = r 4 - 232#64 ∧ readLE heap (r 4 - 224#64) 8 = r 4 - 232#64 ∧
      readLE heap (r 4 - 216#64) 8 = 0#64

/-- The pool consists of three parts. -/
private theorem pool_cover {A : List (Word × Nat)} (one : (r 4 - 248#64, 40) ∈ A)
    (two : keyPart r ∈ A) (three : (r 4 - 192#64, 56) ∈ A) : Covered A (poolPart r) := by
  intro x hit
  have shift (a b : Word) : x - (r 4 - a) = x - (r 4 - 248#64) - (248#64 - a) := by
    ring
  have small : (x - (r 4 - 248#64)).toNat < 112 := hit
  rcases Nat.lt_or_ge (x - (r 4 - 248#64)).toNat 40 with low | high
  · exact ⟨_, one, low⟩
  rcases Nat.lt_or_ge (x - (r 4 - 248#64)).toNat 56 with low' | high'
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
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (run : NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R'
      (verdictParts A.verdict ts) (startOwn r) [] n heap) :
    NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V'
      R' [keyPart r]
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
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (run : NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V'
      R' [keyPart r]
      (verdictParts A.verdict ts ++ keyOwn r) (verdictParts A.verdict ts) n heap) :
    NodeRun (user p) H W K (stepStack r) (stepRanges r K A V R ts) m ⟨k, false, 0⟩ V' R'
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
private theorem key_call (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (regs : CallRegs K r t u) (ret : readLE heap (r 4 - 400#64) 8 = 4307778#64)
    (u7 : u 7 = r 4 - 208#64)
    (room : ∃ j, H.room m (j + c))
    (here : Keyed p lib H W K A fs 0 r m k V R ts x y V R heap)
    (next : ∀ q g out V' R', StepRegs K r t q → q 3 = u 3 →
      Keyed p lib H W K A fs c r m k V R ts x y V' R' out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 178#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨8297552#64, u, g, heap, fs⟩ post := by
  have ⟨u4, _, _, df⟩ := regs
  obtain ⟨saved, run, _, reason, pair, flag, slots, front⟩ := here
  have stack := entry.stack
  have lent := key_lend entry run
  have same := callee_stack u4
  have ready : CallReady p H W K m c 1048576 ⟨k, false, 0⟩ V R [(u 7, 16)] u heap := by
    rw [u7]
    exact ⟨lent.later, callee_link u4 ret, by rw [u4]; region, df,
      callee_own u4 entry.stack,
      same ▸ lent.node, same ▸ lent.extra,
      lent.left (k := c) (room.imp fun j all => by rwa [Nat.zero_add])⟩
  refine leads_handed (entry.calls.keys ready (by rw [u7]; region)) saved.1.keep
    fun q g out q4 kept df' keeps ⟨i', V', R', E', step⟩ same' => ?_
  obtain ⟨rfl, calm, rfl⟩ := step.out
  rw [u7] at step
  obtain ⟨back, copies⟩ := lent.call step same' (callee_top u4) step_deep
  have run := key_back entry back
  rw [Nat.zero_add] at run
  have mine (q : Word × Nat) (mem : q ∈ keyOwn r) := copies q (List.mem_append_right _ mem)
  have high : Copy heap out (r 4 - 136#64) (r 4 - 136#64) 144 := mine (highPart r) (by simp)
  have low : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 144 := mine (slotPart r) (by simp)
  have given : Copy heap out (r 1) (r 1) 16 := mine (r 1, 16) (by simp)
  have byte : Copy heap out (r 8) (r 8) 1 := mine (r 8, 1) (by simp)
  have head : Copy heap out (r 4 - 248#64) (r 4 - 248#64) 40 := mine _ (.head _)
  obtain ⟨one, two⟩ := pair
  obtain ⟨usage, limit, first, last, size⟩ := front
  rw [u4, ret]
  refine next q g out V' R' (regs.back q4 kept df') (by x_fact)
    ⟨saved.copied same' (copy_part (q := savedPart r) (s := highPart r) high (by region)), run,
      calm, reason.moved step.moved (lent.own (A.verdict, 72) (.head _)).1 fun q mem s other => ?_,
        ⟨by x_fact, by x_fact⟩, by x_fact, slots.copied low, by x_fact, by x_fact, by x_fact,
          by x_fact, by x_fact⟩
  rw [callee_top u4] at other
  exact (lent.own q (List.mem_append_left _ mem)).2 s other

set_option maxRecDepth 65536 in
/-- The choice of the key for the pool. -/
private theorem open_key (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (regs : StepRegs K r t u) (opened : Opened p lib A fs r m heap) (room : ∃ j, H.room m (j + c))
    (next : ∀ q g out V' R', StepRegs K r t q → q 3 = u 0 →
      Keyed p lib H W K A fs c r m k V R ts x y V' R' out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 178#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 121#64, u, g, heap, fs⟩ post := by
  obtain ⟨saved, later, stores, slots, one, two⟩ := opened
  obtain ⟨u4, u5, u15, df⟩ := regs
  have stack := entry.stack
  have ⟨host, _⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨⟨shown, fixed⟩, usage, limit⟩ := entry.limits
  replace fixed := fixed_copy (p := user p) later fixed
  have code' := (entry.act.frozen later) .activateStep
  x_run code'
  refine leads_pause (known := fun fin => Changes [poolPart r, (r 4 - 400#64, 8)] heap fin ∧
      readLE fin (r 4 - 400#64) 8 = 4307778#64 ∧ StepSlots A r fin ∧
      readLE fin (r 4 - 248#64) 8 = 0#64 ∧ readLE fin (r 4 - 240#64) 8 = 20000000#64 ∧
      readLE fin (r 4 - 232#64) 8 = r 4 - 232#64 ∧ readLE fin (r 4 - 224#64) 8 = r 4 - 232#64 ∧
      readLE fin (r 4 - 216#64) 8 = 0#64 ∧ Later (user p) m fin) ⟨by region, by x_fact, ?_,
        by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, later⟩ ?_
  · obtain ⟨s1, s2, s3, s4, s5⟩ := slots
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  rintro fin ⟨step, ret, slots, usage, limit, first, last, size, later⟩
  have write : RV64.Span (writes p) (r 4 - 248#64) 112 := by region
  have write' : RV64.Span (writes p) (r 4 - 400#64) 8 := by region
  have same : Frozen (user p) heap fin := changes_frozen (p := user p) step
    (List.forall_mem_cons.mpr ⟨write, List.forall_mem_singleton.mpr write'⟩)
  have low : Part (r 4 - 400#64, 8) (stepStack r) := by region
  have total : Changes [slotPart r, (r 4 - 136#64, 136), stepStack r, poolPart r] m fin :=
    (stores.mono (by simp)).trans (step.parts (List.forall_mem_cons.mpr
      ⟨⟨poolPart r, by simp, .refl⟩, List.forall_mem_singleton.mpr ⟨stepStack r, by simp, low⟩⟩))
  have one : Part (slotPart r) (stepWhole r) := by region
  have two : Part (r 4 - 136#64, 136) (stepWhole r) := by region
  have three : Part (stepStack r) (stepWhole r) := by region
  have four : Part (poolPart r) (stepWhole r) := by region
  have five : Part (r 4 - 136#64, 136) (highPart r) := .head (by decide)
  have whole := entry.node.owned _ (.head _)
  have all : Since H [] [slotPart r, (r 4 - 136#64, 136), stepStack r, poolPart r] 0 m fin := by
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
      .inr ⟨highPart r, by simp, five, .inl (wide (by region))⟩, .inl .refl,
      .inr ⟨poolPart r, .head _, .refl, .inl (wide four)⟩⟩) (by simp)
        (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem
  have verdict (q : Word × Nat) (mem : q ∈ startOwn r) : Apart q (A.verdict, 72) :=
    ((start.own q mem).2 _ (.tail _ (List.mem_append_left _ (.head _)))).symm
  have reason := entry.reason.since all (entry.extra _ (.head _)).1 (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨verdict _ (by simp), (verdict (highPart r) (by simp)).mono five,
      ((entry.extra (A.verdict, 72) (.head _)).2 _ (.head _)).mono three, verdict _ (.head _)⟩)
  have pairs := List.pairwise_cons.mp (start_apart entry)
  have given : Copy m fin (r 1) (r 1) 16 := changes_copy total (by
    have rest := pairs.2
    simp only [stepOwn, List.nil_append, List.pairwise_cons, List.forall_mem_cons] at rest
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rest.1.2.1, rest.2.1.1.mono five, ((entry.own _ (.head _)).2 _ (.head _)).mono three,
      pairs.1 _ (by simp)⟩)
  have byte : Copy m fin (r 8) (r 8) 1 := changes_copy total (by
    have rest := pairs.2
    simp only [stepOwn, List.nil_append, List.pairwise_cons, List.forall_mem_cons] at rest
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rest.1.2.2.1, rest.2.1.2.1.mono five,
      ((entry.own _ (.tail _ (.head _))).2 _ (.head _)).mono three, pairs.1 _ (by simp)⟩)
  obtain ⟨pair, pair'⟩ := entry.pair
  exact key_call entry ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret (by x_fact) room
      ⟨saved.copied same (changes_copy step (List.forall_mem_cons.mpr ⟨by region,
        List.forall_mem_singleton.mpr (by region)⟩)), run,
        ⟨rfl, .refl⟩, reason, ⟨by x_fact, by x_fact⟩, read_copied byte, slots, usage, limit,
          first, last, size⟩
          fun q g out V' R' regs q3 => next q g out V' R' regs (q3.trans (by x_fact))

set_option maxRecDepth 65536 in
/-- The rest of the pool. -/
private theorem open_rest {V' : ChainView} {R' : List (Word × Nat)}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y) (regs : StepRegs K r t u)
    (here : Keyed p lib H W K A fs c r m k V R ts x y V' R' heap)
    (next : ∀ q g out, StepRegs K r t q → q 3 = u 3 →
      StepHere p lib H W K A fs r m V R ts x y
        ⟨⟨k, true, 0⟩, V', (A.pool, 112) :: R', 0#64, 0#64, ts, [], c, readLE m (r 8) 1⟩ out →
      StepVars A r 0#64 out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 283#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 178#64, u, g, heap, fs⟩ post := by
  obtain ⟨u4, u5, u15, df⟩ := regs
  obtain ⟨saved, run, calm, reason, pair, flag, slots, front⟩ := here
  have stack := entry.stack
  have ⟨host, _⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := (entry.act.frozen run.later) .activateStep
  obtain ⟨usage, limit, first, last, size⟩ := front
  x_run code' 283
  refine leads_pause (known := fun out => Changes [(r 4 - 192#64, 56), (r 4 - 368#64, 8),
      (r 4 - 313#64, 1)] heap out ∧ FreshPool (r 4 - 248#64) out ∧ StepVars A r 0#64 out)
        ⟨by region, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
          by x_fact, by x_fact, by x_fact, by x_fact; rfl, by x_fact, by x_fact⟩, ?_, ?_,
            by x_fact; rfl⟩
            fun out ⟨step, fresh, vars⟩ => ?_
  · obtain ⟨s1, s2, s3, s4, s5⟩ := slots
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  · rw [entry.pool]
    x_fact
  refine next _ _ out ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) ?_ vars
  have write : RV64.Span (writes p) (r 4 - 192#64) 56 := by region
  have write' : RV64.Span (writes p) (r 4 - 368#64) 8 := by region
  have write'' : RV64.Span (writes p) (r 4 - 313#64) 1 := by region
  have same : Frozen (user p) heap out := changes_frozen (p := user p) step
    (List.forall_mem_cons.mpr ⟨write, List.forall_mem_cons.mpr
      ⟨write', List.forall_mem_singleton.mpr write''⟩⟩)
  have tail : Part (r 4 - 192#64, 56) (poolPart r) := by region
  have slot : Part (r 4 - 368#64, 8) (slotPart r) := by region
  have slot' : Part (r 4 - 313#64, 1) (slotPart r) := by region
  have one : Part (slotPart r) (stepWhole r) := by region
  have two : Part (poolPart r) (stepWhole r) := by region
  have mine := (run.own (slotPart r) (by simp)).1
  have since : Since H [] [(r 4 - 192#64, 56), (r 4 - 368#64, 8), (r 4 - 313#64, 1)] 0 heap out :=
    .changes step (List.forall_mem_cons.mpr ⟨used_part (run.own _ (.head _)).1 tail,
      List.forall_mem_cons.mpr ⟨used_part mine slot, List.forall_mem_singleton.mpr
        (used_part mine slot')⟩⟩)
  have taken := (run.extra (A.verdict, 72) (.head _)).1
  have run := run.aside (X := startOwn r) (Y := []) since same step_deep (by simp)
    (List.forall_mem_cons.mpr ⟨.inr ⟨_, .head _, tail, .inl ⟨_, .head _, two⟩⟩,
      List.forall_mem_cons.mpr ⟨.inr ⟨slotPart r, by simp, slot, .inl ⟨_, .head _, one⟩⟩,
        List.forall_mem_singleton.mpr (.inr ⟨slotPart r, by simp, slot', .inl ⟨_, .head _, one⟩⟩)⟩⟩)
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
  have given : Copy heap out (r 1) (r 1) 16 := changes_copy step (List.forall_mem_cons.mpr
    ⟨gaps (by simp) tail, List.forall_mem_cons.mpr ⟨rest.1.2.1.mono slot,
      List.forall_mem_singleton.mpr (rest.1.2.1.mono slot')⟩⟩)
  have byte : Copy heap out (r 8) (r 8) 1 := changes_copy step (List.forall_mem_cons.mpr
    ⟨gaps (by simp) tail, List.forall_mem_cons.mpr ⟨rest.1.2.2.1.mono slot,
      List.forall_mem_singleton.mpr (rest.1.2.2.1.mono slot')⟩⟩)
  obtain ⟨one', two'⟩ := pair
  have away : Apart (slotPart r) (A.verdict, 72) :=
    ((run.own (slotPart r) (by simp)).2 _ (.tail _ (List.mem_append_left _ (.head _)))).symm
  refine ⟨saved.copied same (changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩)), ?_, pairs.2, reason.since since
      taken (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨away.mono slot,
        List.forall_mem_singleton.mpr (away.mono slot')⟩⟩), ⟨by x_fact, by x_fact⟩, by x_fact⟩
  · rw [show startOwn r = (A.pool, 112) :: stepOwn r [] by rw [← place]] at run
    exact run.join holds ⟨_, .head _, place ▸ two⟩ (place ▸ pairs.1)
  · exact ((gap _ (.tail _ (List.mem_append_left _ (.head _)))).symm).mono tail

/-- The program creates an empty pool for the transactions of disconnected blocks. -/
theorem leads_stepPool (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (regs : StepRegs K r t u) (opened : Opened p lib A fs r m heap) (room : ∃ j, H.room m (j + c))
    (next : ∀ q g out V' R', StepRegs K r t q → q 3 = u 0 → Calm K V V' →
      StepHere p lib H W K A fs r m V R ts x y
        ⟨⟨k, true, 0⟩, V', (A.pool, 112) :: R', 0#64, 0#64, ts, [], c, readLE m (r 8) 1⟩ out →
      StepVars A r 0#64 out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 283#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 121#64, u, g, heap, fs⟩ post :=
  open_key entry regs opened room fun _ _ _ V' R' regs q3 here =>
    open_rest entry regs here fun q g out regs same => next q g out V' R' regs (same.trans q3)
      here.calm

end BtcLean.Impl.ISA.X86.Chain
