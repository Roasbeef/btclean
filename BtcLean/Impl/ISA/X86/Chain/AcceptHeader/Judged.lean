import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.LogCall
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Refused

/-!
  # A state that a check rejected, in `AcceptBlockHeader` of Core on x86-64

  If `CheckBlockHeader` or `ContextualCheckBlockHeader` rejects the header, the function prints
  the state and the block hash into the log and returns false. The strings of the state stay
  where they are.

  Checked claims:
  * `Inside.checked`: a call that changes the state keeps the frame and the block hash.
  * `Inside.judged`: a call that rejects the state leaves its two strings.
  * `Judged.next`: they survive a step that keeps the state.
  * `Judged.arguments`: the function that prints the state can use them.
  * `Judged.off`: they are not on the stack.
  * `Judged.refused`: they leave the function in the rejected state.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The stack for the functions that check the header. -/
abbrev floor (r : Nat → Word) : Word × Nat := (r 4 - 17448#64, 17216)

/-- A check has rejected the header with the code `code`. The state has the strings `s` and
`v`. The strings `us` are on the stack. -/
structure Judged (p : Permissions) (H : Heap (UserData p)) (fs : Word) (x : BlockHeader)
    (R : List (Word × Nat)) (d : Nat) (us : List Text) (r : Nat → Word) (code : Word)
    (s v : Text) (m heap : Memory) : Prop where
  /-- The strings. -/
  now : Inside p H fs x R d (us ++ [v, s]) r m heap
  /-- The reason. -/
  one : s.at_ = r 2 + 8#64
  /-- The message. -/
  two : v.at_ = r 2 + 40#64
  /-- Both are short. -/
  small : s.size + 1 ≤ 57344 ∧ v.size + 1 ≤ 57344
  /-- The mode of the state is `M_INVALID`. -/
  mode : readLE heap (r 2) 4 = 1#64
  /-- The code. -/
  result : readLE heap (r 2 + 4#64) 4 = code

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log code : Word}
  {R : List (Word × Nat)} {d e cost : Nat} {us vs : List Text} {s v : Text} {r w : Nat → Word}
  {m heap out : Memory}

/-- The step of a check as a step of the function. -/
private theorem whole (h : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 2, 72) ∈ R)
    (step : Since H [] [(r 2, 72), floor r] e heap out) : Since H [] R (d + e) m out := by
  have stack := site.stack
  exact h.texts.step.trans step (by simp) (List.forall_mem_cons.mpr
    ⟨.inl ⟨_, verdict, .refl⟩, List.forall_mem_singleton.mpr (.inl ⟨_, all, by region⟩)⟩)

/-- The step of a check does not touch the frame and the block hash. -/
private theorem beside (site : Site p (user p) lib H P genesis I x fs a c cost r m) :
    ∀ q ∈ [(r 2, 72), floor r], Apart q (r 4 - 64#64, 72) ∧ Apart q (r 4 - 168#64, 32) := by
  have stack := site.stack
  have gap := site.stateGap.symm
  simpa using ⟨⟨gap.mono_right (by region), gap.mono_right (by region)⟩, by region, by region⟩

/-- A call may have changed the state and the stack below the frame. -/
theorem Inside.checked (h : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 2, 72) ∈ R)
    (step : Since H [] [(r 2, 72), floor r] e heap out) (same : Frozen (user p) heap out) :
    Inside p H fs x R (d + e) [] r m out :=
  h.step site step same (by simp) (beside site) (.start (whole h site all verdict step)) (by simp)

/-- A call has rejected the state. -/
theorem Inside.judged (h : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 2, 72) ∈ R)
    (step : Since H [] [(r 2, 72), floor r] e heap out) (same : Frozen (user p) heap out)
    (rejected : RejectedState (user p) H (r 2) code heap out) (short : ShortState (r 2) out) :
    ∃ s v, Judged p H fs x R (d + e) [] r code s v m out := by
  obtain ⟨s, v, one, two, small, small', texts⟩ :=
    (rejected.before h.texts.step).live short (whole h site all verdict step) site.state.taken
  exact ⟨s, v, h.step site step same (by simp) (beside site) texts
    (by simpa [one, two] using ⟨.inr (.inr (.inr rfl)), .inr (.inr (.inl rfl))⟩), one, two,
    ⟨small, small'⟩, rejected.mode, rejected.result⟩

/-- A step that keeps the bytes of the state. -/
theorem Judged.next (h : Judged p H fs x R d us r code s v m heap)
    (now : Inside p H fs x R e (vs ++ [v, s]) r m out) (stay : Copy heap out (r 2) (r 2) 72) :
    Judged p H fs x R e vs r code s v m out := by
  have mode := h.mode
  have result := h.result
  exact ⟨now, h.one, h.two, h.small, by x_fact, by x_fact⟩

/-- The state can be printed. -/
theorem Judged.arguments (h : Judged p H fs x R d us r code s v m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (w6 : w 6 = r 2) :
    Arguments p H log c w heap .state := by
  have object : Owned (reads p) (writes p) 8 (r 2, 72) := site.state.object
  have one := h.now.texts.live s (by simp)
  have two := h.now.texts.live v (by simp)
  rw [h.one, ← w6] at one
  rw [h.two, ← w6] at two
  exact ⟨by rw [w6]; region, _, _, _, _, h.small.1, h.small.2, one, two⟩

/-- The strings of the state are not on the stack. -/
theorem Judged.off (h : Judged p H fs x R d us r code s v m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) {b : Word}
    (part : Part (b, 32) (wholeOf r)) : b ≠ v.at_ ∧ b ≠ s.at_ := by
  have state : Owned (reads p) (writes p) 8 (r 2, 72) := site.state.object
  have gap := site.stateGap.mono part
  rw [h.one, h.two]
  exact ⟨apart_ne (gap.mono_right (by region : Part (r 2 + 40#64, 32) (r 2, 72))) (by decide)
    (by decide), apart_ne (gap.mono_right (by region : Part (r 2 + 8#64, 32) (r 2, 72)))
    (by decide) (by decide)⟩

/-- The function returns false. -/
theorem Judged.refused (h : Judged p H fs x R d [] r code s v m out) (few : d ≤ e)
    (w0 : w 0 = 0#64) (rest : Rest r w) : Refused p H fs R e r code m w out :=
  ⟨w0, rest, h.now.frame, h.now.same, h.now.texts.step.less few,
    h.now.texts.rejected h.one h.two h.mode h.result⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
