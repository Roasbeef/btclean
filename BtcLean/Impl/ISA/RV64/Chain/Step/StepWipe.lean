import BtcLean.Impl.ISA.RV64.Chain.Step.StepEnd
import BtcLean.Impl.ISA.RV64.Chain.Step.TextClear
import BtcLean.Impl.ISA.RV64.Chain.StringDispose

/-!
  # The reset of the verdict in a step of Core's chain activation on RV64

  After a failed block the program moves two empty strings into the texts of the verdict, clears its
  mode and its code, and sets the flag of the caller.

  Checked claims:
  * `leads_stepWipe`: afterwards the verdict is that of a valid block, and the flag is one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell a b t x y : Word}
  {c cap i j k n bound : Nat} {r u : Nat → Word} {m mid heap out : Memory} {V : ChainView}
  {R ts bs cs : List (Word × Nat)} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The place of the empty strings. -/
abbrev tempPart (r : Nat → Word) : Word × Nat := (r 2 - 192#64, 72)

/-- The ranges that the program changes when it clears the verdict at `a`. Its texts have the blocks
`ts`. -/
abbrev wipeRanges (r : Nat → Word) (a : Word) (ts : List (Word × Nat)) : List (Word × Nat) :=
  tempPart r :: stepStack r :: (r 14, 1) :: verdictParts a ts

/-- The ranges at the start. -/
private structure WipePlace (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (a : Word)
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

/-- The ranges of the program. -/
private theorem wipe_place (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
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

/-- The string at `s` is empty and has no block. -/
private def Blank (s : Word) (out : Memory) : Prop :=
  readLE out s 8 = s + 16#64 ∧ readLE out (s + 8#64) 8 = 0#64

/-- The memory while the program clears the verdict. The texts at `o` and `o'` have the lengths `i`
and `j` and the blocks `bs` and `cs`. The empty strings are at `s` and `s'`. -/
private structure Wiping (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (a : Word)
    (ts : List (Word × Nat)) (heap : Memory) (o o' s s' : Word) (bs cs : List (Word × Nat))
    (i j : Nat) (out : Memory) : Prop where
  /-- The changes. -/
  since : Since H [] (wipeRanges r a ts) 0 heap out
  /-- Only writable bytes have changed. -/
  same : Frozen p heap out
  /-- The mode and the code. -/
  valid : readLE out a 4 = 0#64 ∧ readLE out (a + 4#64) 4 = 0#64
  /-- The first empty string. -/
  one : Blank s out
  /-- The second one. -/
  two : Blank s' out
  /-- The first text. -/
  first : StringAt p H o i bs out
  /-- The second text. -/
  second : StringAt p H o' j cs out

/-- The registers while the program clears the verdict. -/
private abbrev WipeRegs (K : ChainPlace) (A : StepPlace) (r : Nat → Word) (t : Word)
    (u : Nat → Word) : Prop :=
  StepRegs K A r t u ∧ u 8 = r 2 - 152#64 ∧ u 18 = r 2 - 184#64

/-- The two texts in the order of the program. -/
private abbrev Wiped (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (a : Word)
    (bs cs : List (Word × Nat)) (heap : Memory) : Nat → Nat → Memory → Prop :=
  Wiping p H r a (bs ++ cs) heap (a + 8#64) (a + 40#64) (r 2 - 184#64) (r 2 - 152#64) bs cs

private theorem temp_place (a : Word) :
    a - 168#64 = a - 184#64 + 16#64 ∧ a - 176#64 = a - 184#64 + 8#64 ∧
      a - 136#64 = a - 152#64 + 16#64 ∧ a - 144#64 = a - 152#64 + 8#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The program creates two empty strings, and it clears the mode and the code. -/
private theorem wipe_open (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (host : Host p lib cell heap)
    (later : Later p m heap) (regs : StepRegs K A r t u)
    (first : StringAt p H (A.verdict + 8#64) i bs heap)
    (second : StringAt p H (A.verdict + 40#64) j cs heap)
    (next : ∀ q out, WipeRegs K A r t q → Wiped p H r A.verdict bs cs heap i j out →
      q 1 = coreRV64ActivateStepBase + 772#64 → q 10 = A.verdict + 8#64 → q 11 = r 2 - 184#64 →
        Leads p lib ⟨coreRV64StringMoveBase, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 730#64, u, heap⟩ post := by
  obtain ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := regs
  have stack := entry.stack
  have object := place.object
  have gap : Apart (r 2 - 192#64, 72) (A.verdict, 72) := place.clear _ (.head _)
  have keep := host.keep
  have code' := (entry.act.frozen later) .activateStep
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 72), (A.verdict, 8)] heap out ∧
    (readLE out A.verdict 4 = 0#64 ∧ readLE out (A.verdict + 4#64) 4 = 0#64) ∧
      (readLE out (r 2 - 184#64) 8 = r 2 - 168#64 ∧ readLE out (r 2 - 176#64) 8 = 0#64) ∧
        readLE out (r 2 - 152#64) 8 = r 2 - 136#64 ∧ readLE out (r 2 - 144#64) 8 = 0#64)
          ⟨by region, ⟨by rv_fact; rfl, by rv_fact; rfl⟩, ⟨by rv_fact, by rv_fact⟩, by rv_fact,
            by rv_fact⟩
            fun out ⟨step, valid, one, two⟩ => ?_
  obtain ⟨e1, e2, e3, e4⟩ := temp_place (r 2)
  rw [e1, e2] at one
  rw [e3, e4] at two
  have front : Part (A.verdict, 8) (A.verdict, 72) := .head (by decide)
  have taken : H.Owned heap A.verdict 72 := place.taken (A.verdict, 72) (by simp)
  have write : Span p.writable (r 2 - 192#64) 72 := by region
  have write' : Span p.writable A.verdict 8 := by region
  have since : Since H [] [(r 2 - 192#64, 72), (A.verdict, 8)] 0 heap out := .changes step
    (List.forall_mem_cons.mpr ⟨place.taken (tempPart r) (by simp),
      List.forall_mem_singleton.mpr (used_part taken front)⟩)
  refine next _ out ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩, by rv_fact, by rv_fact⟩ ⟨since.parts (List.forall_mem_cons.mpr
      ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr ⟨(A.verdict, 72), by simp, front⟩⟩),
        changes_frozen step (List.forall_mem_cons.mpr ⟨write, List.forall_mem_singleton.mpr
          write'⟩), valid, one, two, ?_, ?_⟩ (by rv_fact; rfl) (by rv_fact) (by rv_fact)
  · exact first.since since (taken.field 8 32 (by decide)) (List.forall_mem_cons.mpr
      ⟨gap.mono_right (by region), List.forall_mem_singleton.mpr (by region)⟩)
  · exact second.since since (taken.field 40 32 (by decide)) (List.forall_mem_cons.mpr
      ⟨gap.mono_right (by region), List.forall_mem_singleton.mpr (by region)⟩)

/-- An empty string stays. -/
private theorem Blank.copied {s : Word} (h : Blank s mid) (copy : Copy mid out s s 32) :
    Blank s out := by
  obtain ⟨one, two⟩ := h
  exact ⟨by rv_fact, by rv_fact⟩

/-- The program clears the text at `o` with the empty string at `s`. -/
private theorem wipe_text {o o' s s' : Word} {ds es : List (Word × Nat)}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (host : Host p lib cell out)
    (later : Later p m out) (regs : WipeRegs K A r t u) (link : (u 1).toNat % 2 = 0)
    (wiping : Wiping p H r A.verdict (bs ++ cs) heap o o' s s' ds es i j out)
    (u10 : u 10 = o) (u11 : u 11 = s) (inside : Part (o, 32) (A.verdict, 72))
    (inside' : Part (o', 32) (A.verdict, 72)) (ahead : Apart (o, 32) (A.verdict, 8))
    (off : Apart (o, 32) (o', 32)) (temp : Part (s, 32) (tempPart r))
    (temp' : Part (s', 32) (tempPart r)) (off' : Apart (s, 32) (s', 32))
    (aligned : Owned p.readable p.writable 8 (o, 32))
    (aligned' : Owned p.readable p.writable 8 (s, 32)) (sub : ∀ q ∈ ds, q ∈ bs ++ cs)
    (next : ∀ q fin, WipeRegs K A r t q → Frozen p out fin →
      Wiping p H r A.verdict (bs ++ cs) heap o o' s s' ds es 0 j fin →
        Leads p lib ⟨u 1, q, fin⟩ post) :
    Leads p lib ⟨coreRV64StringMoveBase, u, out⟩ post := by
  obtain ⟨⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, u8, u18⟩ := regs
  obtain ⟨since, frozen, ⟨mode, code⟩, ⟨ptr, size⟩, blank, first, second⟩ := wiping
  subst u10 u11
  have stack := entry.stack
  have top : u 2 - 48#64 = r 2 - 480#64 := by
    rw [u2, BitVec.sub_sub]
    rfl
  have below : Part (r 2 - 480#64, 48) (stepStack r) := by region
  have gap : Apart (r 2 - 480#64, 48) (A.verdict, 72) :=
    (place.clear _ (.tail _ (.head _))).mono below
  have high : Apart (r 2 - 480#64, 48) (tempPart r) := by region
  have parted : Apart (tempPart r) (A.verdict, 72) := place.clear _ (.head _)
  have taken : H.Owned out A.verdict 72 := since.owned (place.taken (A.verdict, 72) (by simp))
  have temps : H.Owned out (r 2 - 192#64) 72 := since.owned (place.taken (tempPart r) (by simp))
  have deep := since.owned (place.taken (stepStack r) (by simp))
  have front : Part (A.verdict, 8) (A.verdict, 72) := .head (by decide)
  refine leads_handed (leads_textClear (H := H) (n := i) (bs := ds) host (entry.act.frozen later)
    link (by rw [top]; region) aligned aligned' ?_ ?_ ?_ ?_ ptr size first fun q mem => ?_)
      host.keep fun q fin q2 saves keeps ⟨step, done, blank'⟩ same => ?_
  · rw [top]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part taken inside, used_part temps temp, used_part deep below⟩
  · rw [top]
    exact gap.mono_right inside
  · rw [top]
    exact high.mono_right temp
  · exact (parted.symm.mono inside).mono_right temp
  · have := place.blocks q (sub q mem)
    rw [top]
    exact ⟨(this _ (.tail _ (.head _))).mono below, ((this _ (.head _)).mono temp).symm⟩
  rw [clearRanges, top] at step
  have clear {q : Word × Nat} (part : Part q (A.verdict, 72)) (off : Apart (u 10, 32) q) :
      ∀ s ∈ (u 10, 32) :: (u 11, 32) :: (r 2 - 480#64, 48) :: ds, Apart s q :=
    List.forall_mem_cons.mpr ⟨off, List.forall_mem_cons.mpr ⟨(parted.mono temp).mono_right part,
      List.forall_mem_cons.mpr ⟨gap.mono_right part, fun s mem =>
        ((place.blocks s (sub s mem) (A.verdict, 72) (by simp)).mono part).symm⟩⟩⟩
  have top' : Copy out fin A.verdict A.verdict 8 :=
    step.copy (used_part taken front) (clear front ahead)
  have other : Copy out fin s' s' 32 := step.copy (used_part temps temp') (List.forall_mem_cons.mpr
    ⟨(parted.symm.mono inside).mono_right temp', List.forall_mem_cons.mpr ⟨off',
      List.forall_mem_cons.mpr ⟨high.mono_right temp', fun s mem =>
        ((place.blocks s (sub s mem) (tempPart r) (.head _)).mono temp').symm⟩⟩⟩)
  refine next q fin ⟨⟨q2.trans u2, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩, by rv_fact, by rv_fact⟩ same ⟨since.trans step (by simp) ?_,
      fun x no => (same x no).trans (frozen x no), ⟨by rv_fact, by rv_fact⟩, blank',
        blank.copied other, done, second.since step (used_part taken inside') (clear inside' off)⟩
  simp only [List.forall_mem_cons]
  exact ⟨.inl ⟨(A.verdict, 72), by simp, inside⟩, .inl ⟨tempPart r, by simp, temp⟩,
    .inl ⟨stepStack r, by simp, below⟩,
      fun q mem => .inl ⟨q, .tail _ (.tail _ (.tail _ (.tail _ (sub q mem)))), .refl⟩⟩

/-- The program works on the texts in turn. -/
private theorem Wiping.swap {o o' s s' : Word} {ts ds es : List (Word × Nat)}
    (h : Wiping p H r a ts heap o o' s s' ds es i j out) :
    Wiping p H r a ts heap o' o s' s es ds j i out :=
  { h with one := h.two, two := h.one, first := h.second, second := h.first }

/-- A callee has changed the stack. -/
private theorem Wiping.step {rs : List (Word × Nat)} (place : WipePlace p H r a bs cs heap)
    (h : Wiped p H r a bs cs heap i j mid) (step : Since H [] rs 0 mid out)
    (same : Frozen p mid out) (inside : ∀ q ∈ rs, Part q (stepStack r)) :
    Wiped p H r a bs cs heap i j out := by
  obtain ⟨since, frozen, ⟨mode, code⟩, one, two, first, second⟩ := h
  have taken : H.Owned mid a 72 := since.owned (place.taken (a, 72) (by simp))
  have temps : H.Owned mid (r 2 - 192#64) 72 := since.owned (place.taken (tempPart r) (by simp))
  have gap (q : Word × Nat) (mem : q ∈ rs) : Apart q (a, 72) :=
    (place.clear _ (.tail _ (.head _))).mono (inside q mem)
  have object := step.copy taken gap
  have temp : Copy mid out (r 2 - 192#64) (r 2 - 192#64) 72 := step.copy temps fun q mem =>
    (show Apart (stepStack r) (r 2 - 192#64, 72) by region).mono (inside q mem)
  refine ⟨since.trans step (by simp) fun q mem => .inl ⟨stepStack r, by simp, inside q mem⟩,
    fun x no => (same x no).trans (frozen x no), ⟨by rv_fact, by rv_fact⟩,
      one.copied (copy_part (q := (r 2 - 184#64, 32)) (s := (r 2 - 192#64, 72)) temp (by region)),
      two.copied (copy_part (q := (r 2 - 152#64, 32)) (s := (r 2 - 192#64, 72)) temp (by region)),
        first.since step (taken.field 8 32 (by decide)) fun q mem => (gap q mem).mono_right
          (by region), second.since step (taken.field 40 32 (by decide)) fun q mem =>
            (gap q mem).mono_right (by region)⟩

/-- The program destroys an empty string. This changes only the stack. -/
private theorem wipe_dispose {s : Word}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (host : Host p lib cell out)
    (later : Later p m out) (regs : WipeRegs K A r t u) (link : (u 1).toNat % 2 = 0)
    (wiped : Wiped p H r A.verdict bs cs heap i j out) (u10 : u 10 = s)
    (temp : Part (s, 32) (tempPart r)) (shown : Shown p.readable 8 (s, 32)) (blank : Blank s out)
    (next : ∀ q fin, WipeRegs K A r t q → Frozen p out fin →
      Wiped p H r A.verdict bs cs heap i j fin → Leads p lib ⟨u 1, q, fin⟩ post) :
    Leads p lib ⟨coreRV64StringDisposeBase, u, out⟩ post := by
  obtain ⟨⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, u8, u18⟩ := regs
  subst u10
  have stack := entry.stack
  have top : u 2 - 4128#64 = r 2 - 4560#64 := by
    rw [u2, BitVec.sub_sub]
    rfl
  have below : Part (r 2 - 4560#64, 4128) (stepStack r) := by region
  have high : Apart (r 2 - 4560#64, 4128) (tempPart r) := by region
  refine leads_handed (leads_dispose (n := 0) (bs := []) host (entry.text.frozen later)
    entry.cover.heaps link (by rw [top]; region) shown (by
      rw [top]
      exact used_part (wiped.since.owned (place.taken (stepStack r) (by simp))) below) (by
        rw [top]
        exact high.mono_right temp) ⟨blank.2, _, blank.1, .inl ⟨rfl, Nat.zero_le _, rfl⟩⟩)
      host.keep fun q fin q2 saves keeps step same => ?_
  exact next q fin ⟨⟨q2.trans u2, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩, by rv_fact, by rv_fact⟩ same (wiped.step place step same
      (List.forall_mem_singleton.mpr (by rwa [top])))

/-- The saved registers, the pointers, the slots and the blocks of the program are apart from what
the program changes. -/
private theorem wiped_apart (here : StepHere p lib H W K A cell r m V R ts x y S heap) :
    ∀ q ∈ S.blocks ++ [(r 2 - 120#64, 120), (r 13, 16), slotPart r],
      H.Owned heap q.1 q.2 ∧ ∀ s ∈ wipeRanges r A.verdict S.texts, Apart s q := by
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := here.run.own s mem
  have still {q s : Word × Nat} (mem : s ∈ stepOwn r S.blocks) (part : Part q s)
      (temp : Apart q (tempPart r)) (flag : Apart q (r 14, 1)) :
      H.Owned heap q.1 q.2 ∧ ∀ s ∈ wipeRanges r A.verdict S.texts, Apart s q := by
    refine ⟨used_part (own s mem).1 part, List.forall_mem_cons.mpr ⟨temp.symm,
      List.forall_mem_cons.mpr ⟨((own s mem).2 _ (.head _)).mono_right part,
        List.forall_mem_cons.mpr ⟨flag.symm, fun t other => ?_⟩⟩⟩⟩
    exact ((own s mem).2 t (.tail _ (List.mem_append_left _ other))).mono_right part
  obtain ⟨_, low, cross⟩ := List.pairwise_append.mp here.off
  simp only [List.pairwise_cons, List.forall_mem_cons] at low cross
  have temp : Part (tempPart r) (highPart r) := .head (by decide)
  refine List.forall_mem_append.mpr ⟨fun b mem => still (List.mem_append_left _ mem) .refl
    ((cross b mem).2.1.mono_right temp) (cross b mem).2.2.2.1, ?_⟩
  have saved : Part (r 2 - 120#64, 120) (highPart r) := by region
  exact List.forall_mem_cons.mpr ⟨still (s := highPart r) (by simp) saved (by region)
    (low.2.1.2.1.mono saved), List.forall_mem_cons.mpr ⟨still (by simp) .refl
      (low.2.1.1.symm.mono_right temp) low.2.2.1.1, List.forall_mem_singleton.mpr
        (still (by simp) .refl (low.1.1.mono_right temp) low.1.2.2.1)⟩⟩

/-- The program has cleared the verdict and set the flag. -/
private theorem StepHere.wiped (here : StepHere p lib H W K A cell r m V R ts x y S heap)
    (step : Since H [] (wipeRanges r A.verdict S.texts) 0 heap out) (same : Frozen p heap out)
    (reason : VerdictAt p H A.verdict 0#64 0#64 S.texts out)
    (flag : readLE out (r 14) 1 = 1#64) :
    StepHere p lib H W K A cell r m V R ts x y
      { S with mode := 0#64, code := 0#64, flag := 1#64 } out := by
  have apart := wiped_apart here
  have copies (q : Word × Nat)
      (mem : q ∈ S.blocks ++ [(r 2 - 120#64, 120), (r 13, 16), slotPart r]) :
      Copy heap out q.1 q.1 q.2 := step.copy (apart q mem).1 (apart q mem).2
  have given : Copy heap out (r 13) (r 13) 16 := copies (r 13, 16) (by simp)
  obtain ⟨one, two⟩ := here.pair
  have wide := here.run.trade (E' := []) (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) (by simp)
    (fun q mem => ⟨.part mem .refl, by simp⟩) fun q mem => .part (List.mem_append_right _
      (by rwa [List.append_nil] at mem)) .refl
  have next := wide.aside (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) step same step_deep (by simp) (by
      simp only [List.nil_append, wipeRanges, List.forall_mem_cons]
      exact ⟨.inr ⟨highPart r, by simp, .head (by decide), .inl ⟨_, .head _, by region⟩⟩,
        .inl .refl, .inr ⟨(r 14, 1), by simp, .refl, .inl ⟨_, .tail _ (.head _), .refl⟩⟩,
          .inr ⟨(A.verdict, 72), by simp, .refl, .inr (by simp)⟩, fun q mem => .inr
            ⟨q, by simp [mem], .refl, .inr (by simp [mem])⟩⟩) (by simp)
              (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem
  refine ⟨here.saved.copied same (copies (r 2 - 120#64, 120) (by simp)), next.trade
    (fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl)
      (fun q mem => ⟨.part (List.mem_append_right _ (List.mem_append_right _ mem)) .refl,
        fun s own => (here.run.own q mem).2 s (.tail _ (List.mem_append_left _ own))⟩)
          fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl,
      here.off, reason, ⟨by rv_fact, by rv_fact⟩, flag⟩

set_option maxRecDepth 65536 in
/-- The program clears the second text. -/
private theorem wipe_second (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (host : Host p lib cell out)
    (later : Later p m out) (regs : WipeRegs K A r t u)
    (wiped : Wiped p H r A.verdict bs cs heap i j out)
    (next : ∀ q fin, WipeRegs K A r t q → Wiped p H r A.verdict bs cs heap i 0 fin →
      Leads p lib ⟨coreRV64ActivateStepBase + 782#64, q, fin⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 772#64, u, out⟩ post := by
  have ⟨⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, u8, u18⟩ := regs
  have stack := entry.stack
  have object := place.object
  have code' := (entry.act.frozen later) .activateStep
  rv_run code'
  refine wipe_text (t := t) entry place host later ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by rv_fact, by rv_fact⟩ (by rv_fact; rfl)
      wiped.swap (by rv_fact) (by rv_fact) (by region) (by region) (by region) (by region)
        (by region) (by region) (by region) (by region) (by region)
          (fun q mem => List.mem_append_right _ mem) fun q fin regs same wiped => ?_
  exact next q fin regs wiped.swap

set_option maxRecDepth 65536 in
/-- The program destroys the empty strings. -/
private theorem wipe_strings (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (host : Host p lib cell heap)
    (later : Later p m heap) (regs : WipeRegs K A r t u)
    (wiped : Wiped p H r A.verdict bs cs heap i j out)
    (next : ∀ q fin, WipeRegs K A r t q → Wiped p H r A.verdict bs cs heap i j fin →
      Leads p lib ⟨coreRV64ActivateStepBase + 802#64, q, fin⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 782#64, u, out⟩ post := by
  have ⟨⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, u8, u18⟩ := regs
  have stack := entry.stack
  have now := later.frozen wiped.same
  have code' := (entry.act.frozen now) .activateStep
  rv_run code'
  refine wipe_dispose (t := t) entry place (host.frozen wiped.same) now ⟨⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by rv_fact,
      by rv_fact⟩ (by rv_fact; rfl) wiped (by rv_fact) (by region) (by region) wiped.two
        fun q fin regs same wiped => ?_
  clear u2 u9 u21 u22 u23 u24 u25 kept u8 u18 code' now
  have ⟨⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, u8, u18⟩ := regs
  have now := later.frozen wiped.same
  have code' := (entry.act.frozen now) .activateStep
  simp only [↓readPut]
  rv_run code'
  refine wipe_dispose (t := t) entry place (host.frozen wiped.same) now ⟨⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by rv_fact,
      by rv_fact⟩ (by rv_fact; rfl) wiped (by rv_fact) (by region) (by region) wiped.one
        fun q fin regs same wiped => ?_
  exact next q fin regs wiped

set_option maxRecDepth 65536 in
/-- The program sets the flag of the caller. -/
private theorem wipe_flag (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (place : WipePlace p H r A.verdict bs cs heap)
    (texts : S.texts = bs ++ cs) (off : ∀ q ∈ bs, ∀ s ∈ cs, Apart q s)
    {w : Nat → Word} (regs : WipeRegs K A r t w)
    (wiped : Wiped p H r A.verdict bs cs heap 0 0 mid)
    (next : ∀ q out, StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs
      { S with mode := 0#64, code := 0#64, flag := 1#64 } q out →
        Leads p lib ⟨coreRV64ActivateStepBase + 810#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 802#64, w, mid⟩ post := by
  have ⟨⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, _, _⟩ := regs
  have ⟨host, _⟩ := frame.here.saved
  replace host := host.frozen wiped.same
  have later := frame.here.run.later.frozen wiped.same
  have stack := entry.stack
  have found := place.flag
  obtain ⟨z, vars⟩ := frame.vars
  have apart := wiped_apart frame.here
  rw [texts] at apart
  have slot48 := (vars.copied (wiped.since.copy (apart (slotPart r) (by simp)).1
    (apart (slotPart r) (by simp)).2)).2.1
  have keep := host.keep
  have code' := (entry.act.frozen later) .activateStep
  rv_run code' 810
  refine leads_pause (known := fun out => Changes [(r 14, 1)] mid out ∧
    readLE out (r 14) 1 = 1#64) ⟨by region, by rv_fact; rfl⟩ fun out ⟨step, flag⟩ => ?_
  have write : Span p.writable (r 14) 1 := by region
  have same := changes_frozen step (List.forall_mem_singleton.mpr write)
  have mine := wiped.since.owned (place.taken (r 14, 1) (by simp))
  have since : Since H [] [(r 14, 1)] 0 mid out := .changes step
    (List.forall_mem_singleton.mpr mine)
  obtain ⟨since', frozen, ⟨mode, code⟩, _, _, first, second⟩ := wiped
  have taken : H.Owned mid A.verdict 72 := since'.owned (place.taken (A.verdict, 72) (by simp))
  have away : Apart (r 14, 1) (A.verdict, 72) := place.clear _ (by simp)
  have object := since.copy taken (List.forall_mem_singleton.mpr away)
  have all : Since H [] (wipeRanges r A.verdict (bs ++ cs)) 0 heap out := since'.trans since
    (by simp) (List.forall_mem_singleton.mpr (.inl ⟨(r 14, 1), by simp, .refl⟩))
  have reason : VerdictAt p H A.verdict 0#64 0#64 S.texts out := by
    refine ⟨place.object, by rv_fact, by rv_fact, ⟨0, 0, bs, cs, texts, ?_, ?_, off⟩,
      frame.here.reason.apart⟩
    · exact first.since since (taken.field 8 32 (by decide)) (List.forall_mem_singleton.mpr
        (away.mono_right (.at_ (s := (A.verdict, 72)) 8#64 32 (Nat.le_of_ble_eq_true rfl))))
    · exact second.since since (taken.field 40 32 (by decide)) (List.forall_mem_singleton.mpr
        (away.mono_right (.at_ (s := (A.verdict, 72)) 40#64 32 (Nat.le_of_ble_eq_true rfl))))
  have total : Frozen p heap out := fun x no => (same x no).trans (frozen x no)
  have here := frame.here.wiped (by rwa [texts]) total reason flag
  have low : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 128 :=
    all.copy (apart (slotPart r) (by simp)).1 (apart (slotPart r) (by simp)).2
  refine next _ out ⟨here, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩, ⟨z, vars.copied low⟩, frame.vector.past all
      (fun q mem => ?_) (fun q mem => vector_apart fun s own => ?_) (by simp), frame.blocks,
        frame.cost, stage, ⟨rfl, rfl⟩⟩
  · exact ((apart (slotPart r) (by simp)).2 q mem).mono_right (by region)
  · rw [← frame.blocks] at own
    exact (apart s (List.mem_append_left _ own)).2 q mem

/-- After a failed block the program clears the verdict and sets the flag of the caller. -/
theorem leads_stepWipe (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩)
    (next : ∀ q out, StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs
      { S with mode := 0#64, code := 0#64, flag := 1#64 } q out →
        Leads p lib ⟨coreRV64ActivateStepBase + 810#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 730#64, u, heap⟩ post := by
  obtain ⟨i, j, bs, cs, texts, first, second, off⟩ := frame.here.reason.texts
  have ⟨host, _⟩ := frame.here.saved
  have later := frame.here.run.later
  have place := wipe_place entry frame.here texts off
  have stack := entry.stack
  have object := place.object
  refine wipe_open entry place host later frame.regs first second fun q out regs wiped q1 q10 q11 =>
    ?_
  have host := host.frozen wiped.same
  refine wipe_text entry place host (later.frozen wiped.same) regs (by rw [q1]; decide) wiped q10
    q11 (by region) (by region) (by region) (by region) (by region) (by region) (by region)
      (by region) (by region) (fun q mem => List.mem_append_left _ mem) fun q' fin regs same
        wiped => ?_
  rw [q1]
  exact wipe_second entry place (host.frozen same) (later.frozen wiped.same) regs wiped
    fun q out regs wiped => wipe_strings entry place frame.here.saved.1 later regs wiped
      fun q out regs wiped => wipe_flag entry frame stage place texts off regs wiped next

end BtcLean.Impl.ISA.RV64.Chain
