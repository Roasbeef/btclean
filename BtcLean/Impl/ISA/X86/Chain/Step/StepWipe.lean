import BtcLean.Impl.ISA.X86.Chain.Step.StepEnd
import BtcLean.Impl.ISA.X86.Chain.Step.TextClear
import BtcLean.Impl.ISA.X86.Chain.Step.WipePlace
import BtcLean.Impl.ISA.X86.Chain.StringDispose

/-!
  # The reset of the verdict in a step of Core's chain activation on x86-64

  After a failed block the program moves two empty strings into the texts of the verdict, clears its
  mode and its code, and sets the flag of the caller.

  Checked claims:
  * `leads_stepWipe`: afterwards the verdict is that of a valid block, and the flag is one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs a b t v x y : Word}
  {c cap i j k n bound : Nat} {r u : Nat → Word} {g : Flags} {m mid heap out : Memory}
  {V : ChainView} {R ts bs cs : List (Word × Nat)} {xs : List Word} {S : StepPoint}
  {post : State → Prop}

/-- The string at `s` is empty and has no block. -/
private def Blank (s : Word) (out : Memory) : Prop :=
  readLE out s 8 = s + 16#64 ∧ readLE out (s + 8#64) 8 = 0#64

/-- The memory while the program clears the verdict. The texts at `o` and `o'` have the lengths `i`
and `j` and the blocks `bs` and `cs`. The empty strings are at `s` and `s'`. -/
private structure Wiping (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (a : Word)
    (ts : List (Word × Nat)) (heap : Memory) (o o' s s' : Word) (bs cs : List (Word × Nat))
    (i j : Nat) (out : Memory) : Prop where
  /-- The changes. -/
  since : Since H [] (wipeRanges r a ts) 0 heap out
  /-- Only writable bytes have changed. -/
  same : Frozen (user p) heap out
  /-- The mode and the code. -/
  valid : readLE out a 4 = 0#64 ∧ readLE out (a + 4#64) 4 = 0#64
  /-- The first empty string. -/
  one : Blank s out
  /-- The second one. -/
  two : Blank s' out
  /-- The first text. -/
  first : StringAt (user p) H o i bs out
  /-- The second text. -/
  second : StringAt (user p) H o' j cs out

/-- The registers while the program clears the verdict. -/
private abbrev WipeRegs (K : ChainPlace) (A : StepPlace) (r u : Nat → Word) : Prop :=
  StepRegs K r A.verdict u ∧ u 3 = r 4 - 128#64 ∧ u 12 = r 4 - 96#64

/-- The registers during a call. -/
private abbrev WipeCall (K : ChainPlace) (A : StepPlace) (r u : Nat → Word) : Prop :=
  CallRegs K r A.verdict u ∧ u 3 = r 4 - 128#64 ∧ u 12 = r 4 - 96#64

/-- The registers after the call. -/
private theorem WipeCall.back {q : Nat → Word} (h : WipeCall K A r u) (top : q 4 = u 4 + 8#64)
    (kept : Keeps saved q u) (df : Forward q) : WipeRegs K A r q := by
  obtain ⟨regs, u3, u12⟩ := h
  exact ⟨regs.back top kept df, by x_fact, by x_fact⟩

/-- The two texts in the order of the program. -/
private abbrev Wiped (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (a : Word)
    (bs cs : List (Word × Nat)) (heap : Memory) : Nat → Nat → Memory → Prop :=
  Wiping p H r a (bs ++ cs) heap (a + 8#64) (a + 40#64) (r 4 - 128#64) (r 4 - 96#64) bs cs

private theorem temp_place (a : Word) :
    a - 112#64 = a - 128#64 + 16#64 ∧ a - 120#64 = a - 128#64 + 8#64 ∧
      a - 80#64 = a - 96#64 + 16#64 ∧ a - 88#64 = a - 96#64 + 8#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The program creates two empty strings, and it clears the mode and the code. -/
private theorem wipe_open (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (later : Later (user p) m heap)
    (regs : StepRegs K r t u) (slots : StepSlots A r heap)
    (first : StringAt (user p) H (A.verdict + 8#64) i bs heap)
    (second : StringAt (user p) H (A.verdict + 40#64) j cs heap)
    (next : ∀ q g out, WipeCall K A r q → Wiped p H r A.verdict bs cs heap i j out →
      readLE out (r 4 - 400#64) 8 = 4308968#64 → q 7 = A.verdict + 8#64 → q 6 = r 4 - 128#64 →
        Leads p lib ⟨coreAMD64StringMoveBase, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1244#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  obtain ⟨u4, u5, u15, df⟩ := regs
  obtain ⟨s1, s2, s3, s4, s5⟩ := slots
  have stack := entry.stack
  have object := place.object
  have gap : Apart (r 4 - 136#64, 72) (A.verdict, 72) := place.clear _ (.head _)
  have deep : Apart (stepStack r) (A.verdict, 72) := place.clear _ (.tail _ (.head _))
  have code' := (entry.act.frozen later) .activateStep
  x_run code'
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 136#64, 72), (A.verdict, 8), (r 4 - 400#64, 8)] heap out ∧
      readLE out (r 4 - 400#64) 8 = 4308968#64 ∧
        (readLE out A.verdict 4 = 0#64 ∧ readLE out (A.verdict + 4#64) 4 = 0#64) ∧
          (readLE out (r 4 - 128#64) 8 = r 4 - 112#64 ∧ readLE out (r 4 - 120#64) 8 = 0#64) ∧
            readLE out (r 4 - 96#64) 8 = r 4 - 80#64 ∧ readLE out (r 4 - 88#64) 8 = 0#64)
              ⟨by region, by x_fact, ⟨by x_fact; rfl, by x_fact; rfl⟩, ⟨by x_fact, by x_fact⟩,
                by x_fact, by x_fact⟩ fun out ⟨step, ret, valid, one, two⟩ => ?_
  obtain ⟨e1, e2, e3, e4⟩ := temp_place (r 4)
  rw [e1, e2] at one
  rw [e3, e4] at two
  have front : Part (A.verdict, 8) (A.verdict, 72) := .head (by decide)
  have low : Part (r 4 - 400#64, 8) (stepStack r) := by region
  have taken : H.Owned heap A.verdict 72 := place.taken (A.verdict, 72) (by simp)
  have write : RV64.Span (writes p) (r 4 - 136#64) 72 := by region
  have write' : RV64.Span (writes p) A.verdict 8 := by region
  have write'' : RV64.Span (writes p) (r 4 - 400#64) 8 := by region
  have since : Since H [] [(r 4 - 136#64, 72), (A.verdict, 8), (r 4 - 400#64, 8)] 0 heap out :=
    .changes step (List.forall_mem_cons.mpr ⟨place.taken (tempPart r) (by simp),
      List.forall_mem_cons.mpr ⟨used_part taken front, List.forall_mem_singleton.mpr
        (used_part (place.taken (stepStack r) (by simp)) low)⟩⟩)
  refine next _ _ out ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact⟩
    ⟨since.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_cons.mpr
      ⟨⟨(A.verdict, 72), by simp, front⟩, List.forall_mem_singleton.mpr ⟨stepStack r, by simp,
        low⟩⟩⟩), changes_frozen (p := user p) step (List.forall_mem_cons.mpr ⟨write,
          List.forall_mem_cons.mpr ⟨write', List.forall_mem_singleton.mpr write''⟩⟩), valid, one,
            two, ?_, ?_⟩ ret (by x_fact) (by x_fact)
  · exact first.since since (taken.field 8 32 (by decide)) (List.forall_mem_cons.mpr
      ⟨gap.mono_right (by region), List.forall_mem_cons.mpr ⟨by region,
        List.forall_mem_singleton.mpr ((deep.mono low).mono_right (by region))⟩⟩)
  · exact second.since since (taken.field 40 32 (by decide)) (List.forall_mem_cons.mpr
      ⟨gap.mono_right (by region), List.forall_mem_cons.mpr ⟨by region,
        List.forall_mem_singleton.mpr ((deep.mono low).mono_right (by region))⟩⟩)

/-- An empty string stays. -/
private theorem Blank.copied {s : Word} (h : Blank s mid) (copy : Copy mid out s s 32) :
    Blank s out := by
  obtain ⟨one, two⟩ := h
  exact ⟨by x_fact, by x_fact⟩

/-- The program clears the text at `o` with the empty string at `s`. -/
private theorem wipe_text {o o' s s' : Word} {ds es : List (Word × Nat)}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (later : Later (user p) m heap)
    (regs : WipeCall K A r u) (ret : readLE out (r 4 - 400#64) 8 = v) (small : v.toNat < 2 ^ 47)
    (wiping : Wiping p H r A.verdict (bs ++ cs) heap o o' s s' ds es i j out)
    (u7 : u 7 = o) (u6 : u 6 = s) (inside : Part (o, 32) (A.verdict, 72))
    (inside' : Part (o', 32) (A.verdict, 72)) (ahead : Apart (o, 32) (A.verdict, 8))
    (off : Apart (o, 32) (o', 32)) (temp : Part (s, 32) (tempPart r))
    (temp' : Part (s', 32) (tempPart r)) (off' : Apart (s, 32) (s', 32))
    (aligned : Owned (reads p) (writes p) 8 (o, 32))
    (aligned' : Owned (reads p) (writes p) 8 (s, 32)) (sub : ∀ q ∈ ds, q ∈ bs ++ cs)
    (next : ∀ q g fin, WipeRegs K A r q →
      Wiping p H r A.verdict (bs ++ cs) heap o o' s s' ds es 0 j fin →
        Leads p lib ⟨v, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64StringMoveBase, u, g, out, fs⟩ post := by
  have ⟨⟨u4, u5, u15, df⟩, u3, u12⟩ := regs
  obtain ⟨since, frozen, ⟨mode, code⟩, ⟨ptr, size⟩, blank, first, second⟩ := wiping
  subst u7 u6
  have stack := entry.stack
  have top : u 4 - 40#64 = r 4 - 440#64 := by
    rw [u4, BitVec.sub_sub]
    rfl
  have below : Part (r 4 - 440#64, 48) (stepStack r) := by region
  have gap : Apart (r 4 - 440#64, 48) (A.verdict, 72) :=
    (place.clear _ (.tail _ (.head _))).mono below
  have high : Apart (r 4 - 440#64, 48) (tempPart r) := by region
  have parted : Apart (tempPart r) (A.verdict, 72) := place.clear _ (.head _)
  have taken : H.Owned out A.verdict 72 := since.owned (place.taken (A.verdict, 72) (by simp))
  have temps : H.Owned out (r 4 - 136#64) 72 := since.owned (place.taken (tempPart r) (by simp))
  have deep := since.owned (place.taken (stepStack r) (by simp))
  have front : Part (A.verdict, 8) (A.verdict, 72) := .head (by decide)
  have short : Part (r 4 - 440#64, 40) (r 4 - 440#64, 48) := .head (by decide)
  refine leads_handed (leads_textClear (H := H) (n := i) (bs := ds) entry.host
    (entry.act.frozen (later.frozen frozen)) (callee_link u4 ret small) df (by rw [u4]; region)
      (by rw [top]; region) aligned aligned' ?_ ?_ ?_ ?_ ptr size first fun q mem => ?_)
        entry.host.keep fun q g fin q4 kept df' keeps ⟨step, done, blank'⟩ same => ?_
  · rw [top]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part taken inside, used_part temps temp, used_part deep (short.trans below)⟩
  · rw [top]
    exact gap.mono_right inside
  · rw [top]
    exact high.mono_right temp
  · exact (parted.symm.mono inside).mono_right temp
  · have := place.blocks q (sub q mem)
    rw [top]
    exact ⟨(this _ (.tail _ (.head _))).mono below, ((this _ (.head _)).mono temp).symm⟩
  rw [clearRanges, top] at step
  replace gap := gap.mono short
  replace high := high.mono short
  replace below := short.trans below
  have clear {q : Word × Nat} (part : Part q (A.verdict, 72)) (off : Apart (u 7, 32) q) :
      ∀ s ∈ (u 7, 32) :: (u 6, 32) :: (r 4 - 440#64, 40) :: ds, Apart s q :=
    List.forall_mem_cons.mpr ⟨off, List.forall_mem_cons.mpr ⟨(parted.mono temp).mono_right part,
      List.forall_mem_cons.mpr ⟨gap.mono_right part, fun s mem =>
        ((place.blocks s (sub s mem) (A.verdict, 72) (by simp)).mono part).symm⟩⟩⟩
  have top' : Copy out fin A.verdict A.verdict 8 :=
    step.copy (used_part taken front) (clear front ahead)
  have other : Copy out fin s' s' 32 := step.copy (used_part temps temp') (List.forall_mem_cons.mpr
    ⟨(parted.symm.mono inside).mono_right temp', List.forall_mem_cons.mpr ⟨off',
      List.forall_mem_cons.mpr ⟨high.mono_right temp', fun s mem =>
        ((place.blocks s (sub s mem) (tempPart r) (.head _)).mono temp').symm⟩⟩⟩)
  rw [u4, ret]
  refine next q g fin (regs.back q4 kept df') ⟨since.trans step (by simp) ?_,
    fun x no => (same x no).trans (frozen x no), ⟨by x_fact, by x_fact⟩, blank',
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

/-- The stack has changed. -/
private theorem Wiping.step {rs : List (Word × Nat)} (place : WipePlace p H r a bs cs heap)
    (h : Wiped p H r a bs cs heap i j mid) (step : Since H [] rs 0 mid out)
    (same : Frozen (user p) mid out) (inside : ∀ q ∈ rs, Part q (stepStack r)) :
    Wiped p H r a bs cs heap i j out := by
  obtain ⟨since, frozen, ⟨mode, code⟩, one, two, first, second⟩ := h
  have taken : H.Owned mid a 72 := since.owned (place.taken (a, 72) (by simp))
  have temps : H.Owned mid (r 4 - 136#64) 72 := since.owned (place.taken (tempPart r) (by simp))
  have gap (q : Word × Nat) (mem : q ∈ rs) : Apart q (a, 72) :=
    (place.clear _ (.tail _ (.head _))).mono (inside q mem)
  have object := step.copy taken gap
  have temp : Copy mid out (r 4 - 136#64) (r 4 - 136#64) 72 := step.copy temps fun q mem =>
    (show Apart (stepStack r) (r 4 - 136#64, 72) by region).mono (inside q mem)
  refine ⟨since.trans step (by simp) fun q mem => .inl ⟨stepStack r, by simp, inside q mem⟩,
    fun x no => (same x no).trans (frozen x no), ⟨by x_fact, by x_fact⟩,
      one.copied (copy_part (q := (r 4 - 128#64, 32)) (s := (r 4 - 136#64, 72)) temp (by region)),
      two.copied (copy_part (q := (r 4 - 96#64, 32)) (s := (r 4 - 136#64, 72)) temp (by region)),
        first.since step (taken.field 8 32 (by decide)) fun q mem => (gap q mem).mono_right
          (by region), second.since step (taken.field 40 32 (by decide)) fun q mem =>
            (gap q mem).mono_right (by region)⟩

/-- The program has stored the return address of a call. -/
private theorem Wiping.pushed (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (place : WipePlace p H r a bs cs heap) (h : Wiped p H r a bs cs heap i j mid)
    (step : Changes [(r 4 - 400#64, 8)] mid out) : Wiped p H r a bs cs heap i j out := by
  have stack := entry.stack
  have low : Part (r 4 - 400#64, 8) (stepStack r) := by region
  have write : RV64.Span (writes p) (r 4 - 400#64) 8 := by region
  exact h.step place (.changes step (List.forall_mem_singleton.mpr (used_part (h.since.owned
    (place.taken (stepStack r) (by simp))) low))) (changes_frozen (p := user p) step
      (List.forall_mem_singleton.mpr write)) (List.forall_mem_singleton.mpr low)

/-- The program destroys an empty string. This changes only the stack. -/
private theorem wipe_dispose {s : Word}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (later : Later (user p) m heap)
    (regs : WipeCall K A r u) (ret : readLE out (r 4 - 400#64) 8 = v) (small : v.toNat < 2 ^ 47)
    (wiped : Wiped p H r A.verdict bs cs heap i j out) (u7 : u 7 = s)
    (temp : Part (s, 32) (tempPart r)) (shown : Shown (reads p) 8 (s, 32)) (blank : Blank s out)
    (next : ∀ q g fin, WipeRegs K A r q → Wiped p H r A.verdict bs cs heap i j fin →
      Leads p lib ⟨v, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64StringDisposeBase, u, g, out, fs⟩ post := by
  have ⟨⟨u4, u5, u15, df⟩, u3, u12⟩ := regs
  subst u7
  have stack := entry.stack
  have top : u 4 - 4104#64 = r 4 - 4504#64 := by
    rw [u4, BitVec.sub_sub]
    rfl
  have below : Part (r 4 - 4504#64, 4104) (stepStack r) := by region
  have high : Apart (r 4 - 4504#64, 4112) (tempPart r) := by region
  refine leads_handed (leads_dispose (n := 0) (bs := []) entry.host
    (entry.text.frozen (later.frozen wiped.same)) entry.cover.heaps (callee_link u4 ret small) df
      (by rw [top]; region) (by rw [u4]; region) shown (by
        rw [top]
        exact used_part (wiped.since.owned (place.taken (stepStack r) (by simp))) below) (by
          rw [top]
          exact high.mono_right temp) ⟨blank.2, _, blank.1, .inl ⟨rfl, Nat.zero_le _, rfl⟩⟩)
      entry.host.keep fun q g fin q4 kept df' keeps step same => ?_
  rw [u4, ret]
  exact next q g fin (regs.back q4 kept df') (wiped.step place step same
    (List.forall_mem_singleton.mpr (by rwa [top])))

/-- The saved registers, the pointers, the slots and the blocks of the program are apart from what
the program changes. -/
private theorem wiped_apart (here : StepHere p lib H W K A fs r m V R ts x y S heap) :
    ∀ q ∈ S.blocks ++ [(r 4 - 64#64, 72), (r 1, 16), slotPart r],
      H.Owned heap q.1 q.2 ∧ ∀ s ∈ wipeRanges r A.verdict S.texts, Apart s q := by
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := here.run.own s mem
  have still {q s : Word × Nat} (mem : s ∈ stepOwn r S.blocks) (part : Part q s)
      (temp : Apart q (tempPart r)) (flag : Apart q (r 8, 1)) :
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
  have saved : Part (r 4 - 64#64, 72) (highPart r) := by region
  exact List.forall_mem_cons.mpr ⟨still (s := highPart r) (by simp) saved (by region)
    (low.2.1.2.1.mono saved), List.forall_mem_cons.mpr ⟨still (by simp) .refl
      (low.2.1.1.symm.mono_right temp) low.2.2.1.1, List.forall_mem_singleton.mpr
        (still (by simp) .refl (low.1.1.mono_right temp) low.1.2.2.1)⟩⟩

/-- The program has cleared the verdict and set the flag. -/
private theorem StepHere.wiped (here : StepHere p lib H W K A fs r m V R ts x y S heap)
    (step : Since H [] (wipeRanges r A.verdict S.texts) 0 heap out)
    (same : Frozen (user p) heap out)
    (reason : VerdictAt (user p) H A.verdict 0#64 0#64 S.texts out)
    (flag : readLE out (r 8) 1 = 1#64) :
    StepHere p lib H W K A fs r m V R ts x y
      { S with mode := 0#64, code := 0#64, flag := 1#64 } out := by
  have apart := wiped_apart here
  have copies (q : Word × Nat)
      (mem : q ∈ S.blocks ++ [(r 4 - 64#64, 72), (r 1, 16), slotPart r]) :
      Copy heap out q.1 q.1 q.2 := step.copy (apart q mem).1 (apart q mem).2
  have given : Copy heap out (r 1) (r 1) 16 := copies (r 1, 16) (by simp)
  obtain ⟨one, two⟩ := here.pair
  have wide := here.run.trade (E' := []) (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) (by simp)
    (fun q mem => ⟨.part mem .refl, by simp⟩) fun q mem => .part (List.mem_append_right _
      (by rwa [List.append_nil] at mem)) .refl
  have next := wide.aside (X := verdictParts A.verdict S.texts ++ stepOwn r S.blocks)
    (Y := S.blocks ++ verdictParts A.verdict S.texts) step same step_deep (by simp) (by
      simp only [List.nil_append, wipeRanges, List.forall_mem_cons]
      exact ⟨.inr ⟨highPart r, by simp, .head (by decide), .inl ⟨_, .head _, by region⟩⟩,
        .inl .refl, .inr ⟨(r 8, 1), by simp, .refl, .inl ⟨_, .tail _ (.head _), .refl⟩⟩,
          .inr ⟨(A.verdict, 72), by simp, .refl, .inr (by simp)⟩, fun q mem => .inr
            ⟨q, by simp [mem], .refl, .inr (by simp [mem])⟩⟩) (by simp)
              (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem
  refine ⟨here.saved.copied same (copies (r 4 - 64#64, 72) (by simp)), next.trade
    (fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl)
      (fun q mem => ⟨.part (List.mem_append_right _ (List.mem_append_right _ mem)) .refl,
        fun s own => (here.run.own q mem).2 s (.tail _ (List.mem_append_left _ own))⟩)
          fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ mem)) .refl,
      here.off, reason, ⟨by x_fact, by x_fact⟩, flag⟩

set_option maxRecDepth 65536 in
/-- The program clears the second text. -/
private theorem wipe_second (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (later : Later (user p) m heap)
    (regs : WipeRegs K A r u) (wiped : Wiped p H r A.verdict bs cs heap i j out)
    (next : ∀ q g fin, WipeRegs K A r q → Wiped p H r A.verdict bs cs heap i 0 fin →
      Leads p lib ⟨coreAMD64ActivateStepBase + 1380#64, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1368#64, u, g, out, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  have ⟨⟨u4, u5, u15, df⟩, u3, u12⟩ := regs
  have stack := entry.stack
  have object := place.object
  have code' := (entry.act.frozen (later.frozen wiped.same)) .activateStep
  x_run code'
  refine leads_pause (known := fun fin => Changes [(r 4 - 400#64, 8)] out fin ∧
    readLE fin (r 4 - 400#64) 8 = 4308980#64) ⟨by region, by x_fact⟩ fun fin ⟨push, ret⟩ => ?_
  refine wipe_text entry place later ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact,
    by x_fact⟩ ret (by decide) (wiped.pushed entry place push).swap (by x_fact) (by x_fact)
      (by region) (by region) (by region) (by region) (by region) (by region) (by region)
        (by region) (by region) (fun q mem => List.mem_append_right _ mem)
          fun q g fin regs wiped => ?_
  exact next q g fin regs wiped.swap

set_option maxRecDepth 65536 in
/-- The program destroys the empty strings. -/
private theorem wipe_strings (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (place : WipePlace p H r A.verdict bs cs heap) (later : Later (user p) m heap)
    (regs : WipeRegs K A r u) (wiped : Wiped p H r A.verdict bs cs heap i j out)
    (next : ∀ q g fin, WipeRegs K A r q → Wiped p H r A.verdict bs cs heap i j fin →
      Leads p lib ⟨coreAMD64ActivateStepBase + 1396#64, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1380#64, u, g, out, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  have ⟨⟨u4, u5, u15, df⟩, u3, u12⟩ := regs
  have stack := entry.stack
  have code' := (entry.act.frozen (later.frozen wiped.same)) .activateStep
  x_run code'
  refine leads_pause (known := fun fin => Changes [(r 4 - 400#64, 8)] out fin ∧
    readLE fin (r 4 - 400#64) 8 = 4308988#64) ⟨by region, by x_fact⟩ fun fin ⟨push, ret⟩ => ?_
  replace wiped := wiped.pushed entry place push
  refine wipe_dispose entry place later ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact,
    by x_fact⟩ ret (by decide) wiped (by x_fact) (by region) (by region) wiped.two
      fun q g fin regs wiped => ?_
  clear u4 u5 u15 df u3 u12 code' push ret
  have ⟨⟨u4, u5, u15, df⟩, u3, u12⟩ := regs
  have code' := (entry.act.frozen (later.frozen wiped.same)) .activateStep
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 400#64, 8)] fin out ∧
    readLE out (r 4 - 400#64) 8 = 4308996#64) ⟨by region, by x_fact⟩ fun out ⟨push, ret⟩ => ?_
  replace wiped := wiped.pushed entry place push
  exact wipe_dispose entry place later ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact,
    by x_fact⟩ ret (by decide) wiped (by x_fact) (by region) (by region) wiped.one next

set_option maxRecDepth 65536 in
/-- The program sets the flag of the caller. -/
private theorem wipe_flag (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (place : WipePlace p H r A.verdict bs cs heap)
    (texts : S.texts = bs ++ cs) (off : ∀ q ∈ bs, ∀ s ∈ cs, Apart q s)
    {w : Nat → Word} (regs : WipeRegs K A r w)
    (wiped : Wiped p H r A.verdict bs cs heap 0 0 mid)
    (next : ∀ q g out, StepEnd p lib H W K A fs r m k V R ts x y A.verdict bound b cap xs
      { S with mode := 0#64, code := 0#64, flag := 1#64 } q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1396#64, w, g, mid, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  have ⟨⟨u4, u5, u15, df⟩, _, _⟩ := regs
  have later := frame.here.run.later.frozen wiped.same
  have stack := entry.stack
  have found := place.flag
  obtain ⟨z, vars⟩ := frame.vars
  have apart := wiped_apart frame.here
  rw [texts] at apart
  have slot := (vars.copied (wiped.since.copy (apart (slotPart r) (by simp)).1
    (apart (slotPart r) (by simp)).2)).1.2.2.2.2
  have code' := (entry.act.frozen later) .activateStep
  x_run code' 1404
  refine leads_pause (known := fun out => Changes [(r 8, 1)] mid out ∧
    readLE out (r 8) 1 = 1#64) ⟨by region, by x_fact; rfl⟩ fun out ⟨step, flag⟩ => ?_
  have write : RV64.Span (writes p) (r 8) 1 := by region
  have same := changes_frozen (p := user p) step (List.forall_mem_singleton.mpr write)
  have mine := wiped.since.owned (place.taken (r 8, 1) (by simp))
  have since : Since H [] [(r 8, 1)] 0 mid out := .changes step
    (List.forall_mem_singleton.mpr mine)
  obtain ⟨since', frozen, ⟨mode, code⟩, _, _, first, second⟩ := wiped
  have taken : H.Owned mid A.verdict 72 := since'.owned (place.taken (A.verdict, 72) (by simp))
  have away : Apart (r 8, 1) (A.verdict, 72) := place.clear _ (by simp)
  have object := since.copy taken (List.forall_mem_singleton.mpr away)
  have all : Since H [] (wipeRanges r A.verdict (bs ++ cs)) 0 heap out := since'.trans since
    (by simp) (List.forall_mem_singleton.mpr (.inl ⟨(r 8, 1), by simp, .refl⟩))
  have reason : VerdictAt (user p) H A.verdict 0#64 0#64 S.texts out := by
    refine ⟨place.object, by x_fact, by x_fact, ⟨0, 0, bs, cs, texts, ?_, ?_, off⟩,
      frame.here.reason.apart⟩
    · exact first.since since (taken.field 8 32 (by decide)) (List.forall_mem_singleton.mpr
        (away.mono_right (.at_ (s := (A.verdict, 72)) 8#64 32 (Nat.le_of_ble_eq_true rfl))))
    · exact second.since since (taken.field 40 32 (by decide)) (List.forall_mem_singleton.mpr
        (away.mono_right (.at_ (s := (A.verdict, 72)) 40#64 32 (Nat.le_of_ble_eq_true rfl))))
  have total : Frozen (user p) heap out := fun x no => (same x no).trans (frozen x no)
  have here := frame.here.wiped (by rwa [texts]) total reason flag
  have low : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 144 :=
    all.copy (apart (slotPart r) (by simp)).1 (apart (slotPart r) (by simp)).2
  refine next _ _ out ⟨here, ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, ⟨z, vars.copied low⟩,
    frame.vector.past all (fun q mem => ?_) (fun q mem => vector_apart fun s own => ?_) (by simp),
      frame.blocks, frame.cost, stage, ⟨rfl, rfl⟩⟩
  · exact ((apart (slotPart r) (by simp)).2 q mem).mono_right (by region)
  · rw [← frame.blocks] at own
    exact (apart s (List.mem_append_left _ own)).2 q mem

/-- After a failed block the program clears the verdict and sets the flag of the caller. The
register for the old tip has the address of the verdict now. -/
theorem leads_stepWipe (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩)
    (next : ∀ q g out, StepEnd p lib H W K A fs r m k V R ts x y A.verdict bound b cap xs
      { S with mode := 0#64, code := 0#64, flag := 1#64 } q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1244#64, u, g, heap, fs⟩ post := by
  obtain ⟨i, j, bs, cs, texts, first, second, off⟩ := frame.here.reason.texts
  have later := frame.here.run.later
  have place := wipe_place entry frame.here texts off
  have stack := entry.stack
  have object := place.object
  have ⟨_, slots, _⟩ := frame.vars
  refine wipe_open entry place later frame.regs slots first second
    fun q g out regs wiped ret q7 q6 => ?_
  refine wipe_text entry place later regs ret (by decide) wiped q7 q6 (by region) (by region)
    (by region) (by region) (by region) (by region) (by region) (by region) (by region)
      (fun q mem => List.mem_append_left _ mem) fun q g fin regs wiped => ?_
  exact wipe_second entry place later regs wiped fun q g out regs wiped =>
    wipe_strings entry place later regs wiped fun q g out regs wiped =>
      wipe_flag entry frame stage place texts off regs wiped next

end BtcLean.Impl.ISA.X86.Chain
