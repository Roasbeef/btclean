import BtcLean.Impl.ISA.RV64.Chain.Tip.Covers
import BtcLean.Impl.ISA.RV64.Chain.Tip.RangesKept
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRest
import BtcLean.Impl.ISA.X86.Chain.Step.StepHere

/-!
  # A program on x86-64 that changes the tip of the active chain

  The program has a list of ranges of its own, such as parts of its frame, blocks and the verdict
  of its caller. It lends some of them to the functions that it calls. A function returns another
  list of ranges in their place. The description is that for RV64 with the frame of x86-64.

  Checked claims:
  * `TipSaved.copied`: the saved registers survive a step that keeps the frame.
  * `TipRun.start`: the description holds after the prologue.
  * `TipRun.perm`: the order of the own ranges does not matter.
  * `TipRun.clear`: the own ranges are apart from each other and from the stack.
  * `TipRun.still`, `TipRun.called`: the other ranges keep their bytes and blocks.
  * `TipRun.aside`, `TipRun.stored`: the description survives a step of the program.
  * `TipRun.call`: it survives a call, and the other ranges keep their bytes.
  * `TipRun.ready`: the program can call a function of the node.
  * `TipRun.grant`, `TipRun.release`: it survives a request and the return of blocks.
  * `TipRun.finish`: at the return the lent ranges go back to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The host, the code, the return address, the saved registers and the copy of the guard. The
program pushes RBP, R15, R14, R13, R12 and RBX. -/
def TipSaved (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (m heap : Memory) :
    Prop :=
  Host p lib fs ∧ ChainCode p heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 5 ∧ readLE heap (r 4 - 16#64) 8 = r 15 ∧
    readLE heap (r 4 - 24#64) 8 = r 14 ∧ readLE heap (r 4 - 32#64) 8 = r 13 ∧
    readLE heap (r 4 - 40#64) 8 = r 12 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
theorem TipSaved.copied {p : Permissions} {lib : Library} {fs : Word} {r : Nat → Word}
    {m mid heap : Memory} (saved : TipSaved p lib fs r m mid) (same : Frozen (user p) mid heap)
    (top : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) : TipSaved p lib fs r m heap := by
  obtain ⟨host, code, back, s5, s15, s14, s13, s12, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨host, code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact⟩

/-- The guard and the saved registers. -/
abbrev topPart (r : Nat → Word) : Word × Nat := (r 4 - 64#64, 72)

/-- The function started with the registers `r` and the memory `m`, and now the memory is `heap`.
Its callees may use the stack `Q`. The node has the state `V` in the ranges `R`. The program has
the ranges `own`. It has changed only the ranges `rs` and memory that was not in use, and it has
used at most `n` units of the room. -/
structure TipRun (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (fs : Word) (r : Nat → Word) (m : Memory) (Q : Word × Nat)
    (rs : List (Word × Nat)) (i : Stage) (V : ChainView) (R own : List (Word × Nat)) (n : Nat)
    (heap : Memory) : Prop where
  /-- The saved registers and the guard. -/
  saved : TipSaved p lib fs r m heap
  /-- The node and the ranges. -/
  run : NodeRun (user p) H W K Q rs m i V R [] (topPart r :: own) (topPart r :: own) n heap
  /-- The own ranges do not overlap. -/
  off : (topPart r :: own).Pairwise Apart
  /-- The program may change the stack of the callees. -/
  deep : ∃ s ∈ rs, Part Q s
  /-- This stack. -/
  stack : Owned (reads p) (writes p) 16 Q

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W W' : NodeRest H}
  {K : ChainPlace} {fs a : Word} {r u q : Nat → Word} {m mid heap : Memory} {Q b : Word × Nat}
  {rs R R' own as bs S X X' E' Z : List (Word × Nat)} {i i' : Stage} {V V' : ChainView}
  {n c s k : Nat} {out : NodeClaim}

/-- The start of the function. The program has saved its registers. The parts `S` of the stack and
the ranges `X` of the caller belong to the program. -/
theorem TipRun.start (ready : CallReady p H W K m0 c s i V R X r m)
    (parts : ∀ q ∈ Q :: topPart r :: S, Part q (callStack s r))
    (off : (Q :: topPart r :: S).Pairwise Apart) (lent : X.Pairwise Apart)
    (stack : Owned (reads p) (writes p) 16 Q) (write : RV64.Span (writes p) (r 4 - 64#64) 64)
    (step : Changes ((r 4 - 64#64, 64) :: Z) m heap)
    (inner : ∀ q ∈ Z, RV64.Span (writes p) q.1 q.2 ∧ (Part q Q ∨ ∃ s ∈ S, Part q s))
    (saved : TipSaved p lib fs r m heap) :
    TipRun p lib H W K fs r m Q (callStack s r :: (X ++ nodeParts K V R)) i V R (S ++ X) 0
      heap := by
  have whole := ready.node.owned _ (.head _)
  have away (q : Word × Nat) (mem : q ∈ Q :: topPart r :: S) :
      H.Owned m q.1 q.2 ∧ ∀ b ∈ X ++ nodeParts K V R, Apart q b := by
    have part := parts q mem
    refine ⟨used_part whole part, List.forall_mem_append.mpr ⟨fun b mem => ?_, fun b mem => ?_⟩⟩
    · exact ((ready.extra b mem).2 _ (.head _)).mono part
    · exact (ready.node.below b mem).mono part
  have node := ready.node.shift (away Q (.head _)).1 fun q mem =>
    (away Q (.head _)).2 q (List.mem_append_right _ mem)
  have deep : ∃ t ∈ callStack s r :: (X ++ nodeParts K V R), Part Q t :=
    ⟨_, .head _, parts Q (.head _)⟩
  have gaps := List.pairwise_cons.mp off
  have own : ∀ q ∈ topPart r :: (S ++ X),
      H.Owned m q.1 q.2 ∧ ∀ t ∈ Q :: ([] ++ nodeParts K V R), Apart t q := by
    intro q mem
    have cases : q ∈ topPart r :: S ∨ q ∈ X := by simpa [or_assoc] using mem
    rcases cases with mem | mem
    · have here := away q (.tail _ mem)
      exact ⟨here.1, List.forall_mem_cons.mpr ⟨gaps.1 q mem, fun t other =>
        (here.2 t (List.mem_append_right _ other)).symm⟩⟩
    · have here := ready.extra q mem
      exact ⟨here.1, List.forall_mem_cons.mpr ⟨(away Q (.head _)).2 q (List.mem_append_left _ mem),
        fun t other => here.2 t (.tail _ other)⟩⟩
  have run := NodeRun.start (rs := callStack s r :: (X ++ nodeParts K V R)) node (by simp) own
    fun q mem => ⟨q, .tail _ (List.mem_append_right _ mem), .refl⟩
  have top := parts (topPart r) (.tail _ (.head _))
  have used (q : Word × Nat) (mem : q ∈ Z) : H.Owned m q.1 q.2 := by
    rcases (inner q mem).2 with part | ⟨s, own, part⟩
    · exact used_part (away Q (.head _)).1 part
    · exact used_part (away s (.tail _ (.tail _ own))).1 part
  have low : Part (r 4 - 64#64, 64) (topPart r) := by region
  have next := run.aside (X := topPart r :: (S ++ X)) (Y := []) (bs := [])
    (.changes step (List.forall_mem_cons.mpr ⟨used_part (own _ (.head _)).1 low, used⟩))
    (changes_frozen (p := user p) step (List.forall_mem_cons.mpr ⟨write, fun q mem =>
      (inner q mem).1⟩)) deep (by simp)
      (List.forall_mem_cons.mpr ⟨.inr ⟨_, .head _, low, .inl ⟨_, .head _, top⟩⟩, fun q mem =>
        (inner q mem).2.imp_right fun ⟨s, mine, part⟩ => ⟨s, .tail _ (List.mem_append_left _ mine),
          part, .inl ⟨_, .head _, parts s (.tail _ (.tail _ mine))⟩⟩⟩) (by simp)
        (fun q mem => ⟨mem, by simp⟩) (by simp)
  refine ⟨saved, next.trade (by simp) (fun q mem => ⟨.part mem .refl, by simp⟩) fun q mem => ?_,
    ?_, deep, stack⟩
  · have cases : q ∈ topPart r :: S ∨ q ∈ X := by simpa [or_assoc] using mem
    rcases cases with mem | mem
    · exact .part (.head _) (parts q (.tail _ mem))
    · exact .part (.tail _ (List.mem_append_left _ (List.mem_append_left _ mem))) .refl
  · rw [← List.cons_append]
    exact List.pairwise_append.mpr ⟨gaps.2, lent, fun q mem t other =>
      (away q (.tail _ mem)).2 t (List.mem_append_left _ other)⟩

/-- The order of the own ranges does not matter. -/
theorem TipRun.perm (h : TipRun p lib H W K fs r m Q rs i V R own n heap)
    (same : own.Perm as) : TipRun p lib H W K fs r m Q rs i V R as n heap := by
  have all : (topPart r :: own).Perm (topPart r :: as) := same.cons _
  refine ⟨h.saved, h.run.trade (by simp) (fun q mem => ⟨.part (all.mem_iff.mpr mem) .refl, by
    simp⟩) fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ ?_)) .refl,
      (all.pairwise_iff fun gap => gap.symm).mp h.off, h.deep, h.stack⟩
  rw [List.append_nil] at mem
  exact all.mem_iff.mpr mem

/-- A range of the program is in use and apart from the node and the stack. -/
theorem TipRun.mine (h : TipRun p lib H W K fs r m Q rs i V R own n heap) (mem : b ∈ own) :
    H.Owned heap b.1 b.2 ∧ ∀ s ∈ Q :: nodeParts K V R, Apart s b := by
  have := h.run.own b (.tail _ mem)
  rwa [List.nil_append] at this

/-- It is apart from the saved registers. -/
theorem TipRun.below (h : TipRun p lib H W K fs r m Q rs i V R own n heap) (mem : b ∈ own) :
    Apart (topPart r) b := (List.pairwise_cons.mp h.off).1 b mem

/-- The other ranges are apart from the ranges `X` and from the stack. -/
theorem TipRun.clear (h : TipRun p lib H W K fs r m Q rs i V R (as ++ (X ++ bs)) n heap)
    (inside : ∀ q ∈ S, Part q Q) (mem : b ∈ as ++ bs) : ∀ q ∈ X ++ S, Apart q b := by
  have here := (List.pairwise_cons.mp h.off).2
  simp only [List.pairwise_append, List.mem_append] at here
  obtain ⟨_, ⟨_, _, cross⟩, cross'⟩ := here
  refine List.forall_mem_append.mpr ⟨fun q other => ?_, fun q other => ?_⟩
  · exact (List.mem_append.mp mem).elim (fun mem => (cross' b mem q (.inl other)).symm)
      fun mem => cross q other b mem
  · refine ((h.mine (b := b) ?_).2 Q (.head _)).mono (inside q other)
    simp only [List.mem_append] at mem ⊢
    tauto

/-- The ranges `bs` keep their bytes and blocks in a step in the other ranges. -/
theorem TipRun.still (h : TipRun p lib H W K fs r m Q rs i V R (as ++ (X ++ bs)) n mid)
    (step : Since H X S c mid heap) (some : ∀ b ∈ X, 0 < b.2)
    (inside : ∀ q ∈ S, Part q Q ∨ ∃ s ∈ as, Part q s) : RangesKept H bs mid heap := by
  have here := (List.pairwise_cons.mp h.off).2
  simp only [List.pairwise_append, List.mem_append] at here
  obtain ⟨_, ⟨_, _, cross⟩, cross'⟩ := here
  refine step.settled some (fun q mem => (h.mine (by simp [mem])).1) fun q mem =>
    List.forall_mem_append.mpr ⟨fun s other => cross s other q mem, fun s other => ?_⟩
  rcases inside s other with part | ⟨t, own, part⟩
  · exact ((h.mine (b := q) (by simp [mem])).2 Q (.head _)).mono part
  · exact (cross' t own q (.inr mem)).mono part

/-- The own ranges keep their bytes and blocks in a call that does not get them. -/
theorem TipRun.called (h : TipRun p lib H W K fs r m Q rs i V R (as ++ (X ++ bs)) n mid)
    (step : NodeStep (user p) H W' K c s V R X (stackTop u) mid out q heap i' V' R' X')
    (stack : callStack s u = Q) : RangesKept H (topPart r :: (as ++ bs)) mid heap := by
  subst stack
  have here := h.off
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append] at here
  obtain ⟨top, _, ⟨_, _, cross⟩, cross'⟩ := here
  have own (b : Word × Nat) (mem : b ∈ topPart r :: (as ++ bs)) :
      H.Owned mid b.1 b.2 ∧ ∀ t ∈ callStack s u :: nodeParts K V R, Apart t b := by
    refine (List.mem_cons.mp mem).elim (fun e => ?_) fun mem => h.mine ?_
    · exact e ▸ h.run.own _ (.head _)
    · simp only [List.mem_append] at mem ⊢
      tauto
  refine step.moved.settled (fun b mem => (own b mem).1) fun b mem => List.forall_mem_cons.mpr
    ⟨(own b mem).2 _ (.head _), List.forall_mem_append.mpr ⟨fun t other => ?_, fun t other =>
      (own b mem).2 t (.tail _ other)⟩⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (top t (.inr (.inl other))).symm
  · exact (List.mem_append.mp mem).elim (fun mem => (cross' b mem t (.inl other)).symm)
      fun mem => cross t other b mem

/-- A step of the program in its own ranges and on the stack. -/
theorem TipRun.aside (h : TipRun p lib H W K fs r m Q rs i V R own n mid)
    (step : Since H [] S c mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ S, Part q Q ∨ ∃ s ∈ own, Part q s) :
    TipRun p lib H W K fs r m Q rs i V R own (n + c) heap := by
  have top := h.run.own (topPart r) (.head _)
  refine ⟨h.saved.copied same (step.copy top.1 fun q mem => ?_), h.run.aside step same h.deep
    (by simp) (fun q mem => (inside q mem).imp_right fun ⟨s, mem, part⟩ =>
      ⟨s, .tail _ mem, part, .inr (.tail _ mem)⟩) (by simp) (fun q mem => ⟨mem, by simp⟩)
        fun _ mem => mem, h.off, h.deep, h.stack⟩
  rcases inside q mem with part | ⟨s, mem, part⟩
  · exact (top.2 Q (.head _)).mono part
  · exact (h.below mem).symm.mono part

/-- A step of the program that only stores values in its own ranges. -/
theorem TipRun.stored (h : TipRun p lib H W K fs r m Q rs i V R own n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, RV64.Span (writes p) q.1 q.2 ∧ ∃ s ∈ own, Part q s) :
    TipRun p lib H W K fs r m Q rs i V R own n heap :=
  h.aside (.changes step fun q mem =>
      have ⟨_, _, mem, part⟩ := inside q mem
      used_part (h.mine mem).1 part)
    (changes_frozen step fun q mem => (inside q mem).1) fun q mem => .inr (inside q mem).2

/-- The own ranges keep their bytes, and the lent ranges `X` have become the ranges `X'`. -/
theorem TipRun.call (h : TipRun p lib H W K fs r m Q rs i V R (as ++ (X ++ bs)) n mid)
    (step : NodeStep (user p) H W' K c s V R X (stackTop u) mid out q heap i' V' R' X')
    (same : Frozen (user p) mid heap)
    (stack : callStack s u = Q) (off : X'.Pairwise Apart) :
    TipRun p lib H W' K fs r m Q rs i' V' R' (as ++ (X' ++ bs)) (n + c) heap ∧
      ∀ q ∈ topPart r :: (as ++ bs), Copy mid heap q.1 q.1 q.2 := by
  have here := h.off
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append] at here
  obtain ⟨top, asOff, ⟨_, bsOff, cross⟩, cross'⟩ := here
  have lent : ∀ q ∈ topPart r :: (as ++ bs), ∀ s ∈ X, Apart s q := by
    refine List.forall_mem_cons.mpr ⟨fun s mem => (top s (.inr (.inl mem))).symm,
      List.forall_mem_append.mpr ⟨fun q mem s other => (cross' q mem s (.inl other)).symm,
        fun q mem s other => cross s other q mem⟩⟩
  have some (q : Word × Nat) (mem : q ∈ topPart r :: (as ++ bs)) :
      q ∈ topPart r :: (as ++ (X ++ bs)) := by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have part (q : Word × Nat) (mem : q ∈ X) : q ∈ topPart r :: (as ++ (X ++ bs)) := by
    simp only [List.mem_cons, List.mem_append]
    tauto
  have wide := h.run.trade (E' := X) (X := topPart r :: (as ++ bs))
    (Y := topPart r :: (as ++ (X ++ bs))) (fun q mem => .part (part q mem) .refl)
    (fun q mem => ⟨.part (some q mem) .refl, lent q mem⟩)
    fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ ((List.mem_append.mp
      mem).elim id (part q)))) .refl
  obtain ⟨run, copies⟩ := wide.call step same stack h.deep
  have apart (q : Word × Nat) (mem : q ∈ topPart r :: (as ++ bs)) (s : Word × Nat)
      (other : s ∈ X') : Apart s q :=
    (run.own q mem).2 s (.tail _ (List.mem_append_left _ other))
  have cover (q : Word × Nat) (mem : q ∈ topPart r :: (as ++ (X' ++ bs))) :
      q ∈ X' ∨ q ∈ topPart r :: (as ++ bs) := by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  refine ⟨⟨h.saved.copied same (copies _ (.head _)), run.trade (by simp) (fun q mem =>
    ⟨.part (List.mem_append.mpr (cover q mem)) .refl, by simp⟩) fun q mem => ?_, ?_, h.deep,
      h.stack⟩, copies⟩
  · rw [List.append_nil] at mem
    rcases cover q mem with mem | mem
    · exact .part (List.mem_append_right _ (List.mem_append_right _ mem)) .refl
    · exact .part (List.mem_append_right _ (List.mem_append_left _ (some q mem))) .refl
  · simp only [List.pairwise_cons, List.pairwise_append, List.mem_append]
    refine ⟨fun q mem => ?_, asOff, ⟨off, bsOff, fun s other q mem => apart q (.tail _
      (List.mem_append_right _ mem)) s other⟩, fun q mem s other => ?_⟩
    · rcases mem with mem | mem | mem
      · exact top q (.inl mem)
      · exact (apart _ (.head _) q mem).symm
      · exact top q (.inr (.inr mem))
    · rcases other with other | other
      · exact (apart q (.tail _ (List.mem_append_left _ mem)) s other).symm
      · exact cross' q mem s (.inr other)

/-- The program can call a function of the node. -/
theorem TipRun.ready (h : TipRun p lib H W K fs r m Q rs i V R (as ++ (X ++ bs)) n mid)
    (stack : callStack s u = Q) (link : Canonical (readLE mid (u 4) 8))
    (top : Shown (reads p) 8 (u 4, 8)) (df : Forward u)
    (own : Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 s, s - 8))
    (room : ∃ j, H.room m (j + (n + c))) : CallReady p H W K m c s i V R X u mid := by
  subst stack
  exact ⟨h.run.later, link, top, df, own, h.run.node, fun q mem => h.mine (by simp [mem]),
    h.run.left room⟩

/-- The program requests a block. -/
theorem TipRun.grant (h : TipRun p lib H W K fs r m Q rs i V R own n mid)
    (step : H.Grant S mid heap k a) (same : Frozen (user p) mid heap) (inside : ∀ q ∈ S, Part q Q) :
    TipRun p lib H W K fs r m Q rs i V R ((a, k) :: own) (n + units k) heap := by
  have next := h.aside (.grant step) same fun q mem => .inl (inside q mem)
  have run := h.run.grant step same h.deep inside
  have fresh (q : Word × Nat) (mem : q ∈ topPart r :: own) : Apart (a, k) q :=
    (unused_grant step).apart (h.run.own q mem).1
  have swap (q : Word × Nat) : q ∈ topPart r :: (a, k) :: own ↔ q ∈ (a, k) :: topPart r :: own := by
    simp only [List.mem_cons]
    tauto
  refine ⟨next.saved, run.trade (by simp) (fun q mem => ⟨.part ((swap q).mp mem) .refl, by simp⟩)
    fun q mem => .part (List.mem_append_right _ (List.mem_append_left _ ?_)) .refl, ?_, h.deep,
      h.stack⟩
  · rw [List.append_nil] at mem
    exact (swap q).mp mem
  · obtain ⟨top, rest⟩ := List.pairwise_cons.mp h.off
    exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨(fresh _ (.head _)).symm, top⟩,
      List.pairwise_cons.mpr ⟨fun q mem => fresh q (.tail _ mem), rest⟩⟩

/-- The program returns blocks. -/
theorem TipRun.release (h : TipRun p lib H W K fs r m Q rs i V R (as ++ (X ++ bs)) n mid)
    (step : Since H X S c mid heap) (same : Frozen (user p) mid heap) (some : ∀ b ∈ X, 0 < b.2)
    (inside : ∀ q ∈ S, Part q Q ∨ ∃ s ∈ as ++ bs, Part q s) :
    TipRun p lib H W K fs r m Q rs i V R (as ++ bs) (n + c) heap := by
  have here := h.off
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append] at here
  obtain ⟨top, asOff, ⟨_, bsOff, cross⟩, cross'⟩ := here
  have lent : ∀ q ∈ topPart r :: (as ++ bs), ∀ s ∈ X, Apart s q := by
    refine List.forall_mem_cons.mpr ⟨fun s mem => (top s (.inr (.inl mem))).symm,
      List.forall_mem_append.mpr ⟨fun q mem s other => (cross' q mem s (.inl other)).symm,
        fun q mem s other => cross s other q mem⟩⟩
  have more (q : Word × Nat) (mem : q ∈ topPart r :: (as ++ bs)) :
      q ∈ topPart r :: (as ++ (X ++ bs)) := by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have own := h.run.own (topPart r) (.head _)
  have parts : ∀ q ∈ X ++ S, Part q Q ∨ ∃ s ∈ as ++ (X ++ bs), Part q s := by
    refine List.forall_mem_append.mpr ⟨fun q mem => .inr ⟨q, by simp [mem], .refl⟩,
      fun q mem => (inside q mem).imp_right fun ⟨s, mem, part⟩ => ⟨s, ?_, part⟩⟩
    simp only [List.mem_append] at mem ⊢
    tauto
  have gap : ∀ q ∈ X ++ S, Apart q (topPart r) := by
    intro q mem
    rcases parts q mem with part | ⟨s, mem, part⟩
    · exact (own.2 Q (.head _)).mono part
    · exact (h.below mem).symm.mono part
  have frame : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72 := fun j lt => by
    refine (step.keeps _ (own.1 j lt) ?_).1
    refine outside_iff.mpr fun q mem hit => ?_
    exact gap q mem _ hit (hits_offset (a := r 4 - 64#64) lt)
  refine ⟨h.saved.copied same frame, h.run.aside step same h.deep some (fun q mem =>
    (parts q mem).imp_right fun ⟨s, mem, part⟩ => ⟨s, .tail _ mem, part, .inr (.tail _ mem)⟩)
      (fun b mem => ⟨b, .tail _ (List.mem_append_right _ (List.mem_append_left _ mem)), .refl⟩)
      (fun q mem => ⟨more q mem, fun b other => lent q mem b other⟩) more, ?_, h.deep, h.stack⟩
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append]
  exact ⟨fun q mem => top q (mem.imp_right .inr), asOff, bsOff, fun q mem s other =>
    cross' q mem s (.inr other)⟩

/-- At the return the ranges `E'` go back to the caller. The other ranges are parts of the stack
of the function. -/
theorem TipRun.finish
    (h : TipRun p lib H W K fs r m Q (callStack s r :: (X ++ nodeParts K V' R')) i V R (E' ++ S)
      n heap)
    (cover : Covered (Q :: topPart r :: S) (callStack s r)) (result : out q i V R E' heap) :
    NodeStep (user p) H W K n s V' R' X (stackTop r) m out q heap i V R E' := by
  have own (b : Word × Nat) (mem : b ∈ topPart r :: S) :
      H.Owned heap b.1 b.2 ∧ ∀ t ∈ Q :: nodeParts K V R, Apart t b := by
    refine (List.mem_cons.mp mem).elim (fun e => ?_) fun mem => h.mine (by simp [mem])
    exact e ▸ h.run.own _ (.head _)
  have used : H.Owned heap (callStack s r).1 (callStack s r).2 := fun j lt => by
    obtain ⟨t, mem, hit⟩ := cover _ (hits_offset lt)
    have all : ∀ b ∈ Q :: topPart r :: S, H.Owned heap b.1 b.2 :=
      List.forall_mem_cons.mpr ⟨h.run.node.owned Q (.head _), fun b mem => (own b mem).1⟩
    exact (all t mem).hit hit
  have back (b : Word × Nat) (mem : b ∈ E') := h.mine (b := b) (List.mem_append_left _ mem)
  have apart (b : Word × Nat) (mem : b ∈ E') (t : Word × Nat) (other : t ∈ S) : Apart t b :=
    ((List.pairwise_append.mp (List.pairwise_cons.mp h.off).2).2.2 b mem t other).symm
  refine ⟨h.run.node.shift used fun b mem => cover.apart ?_, fun b mem => ⟨(back b mem).1,
    List.forall_mem_cons.mpr ⟨cover.apart ?_, fun t other => (back b mem).2 t (.tail _ other)⟩⟩,
      h.run.moved.owns fun b mem => ⟨b, ?_, .refl⟩, result⟩
  · exact List.forall_mem_cons.mpr ⟨h.run.node.below b mem, fun t other =>
      ((own t other).2 b (.tail _ mem)).symm⟩
  · exact List.forall_mem_cons.mpr ⟨(back b mem).2 Q (.head _), List.forall_mem_cons.mpr
      ⟨h.below (List.mem_append_left _ mem), apart b mem⟩⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil] at mem ⊢
    tauto

end BtcLean.Impl.ISA.X86.Chain
