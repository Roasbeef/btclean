import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Calls
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The state after a failed check in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `Inside.checked`: a call that changes the state keeps the frame and the block hash.
  * `Inside.judged`: a call that rejects the state leaves its two strings.
  * `Judged.next`: they survive a step that keeps the state.
  * `Judged.arguments`: the function that prints the state can use them.
  * `Judged.off`: they are not on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A check has rejected the header with the code `code`. The state has the strings `s` and
`v`. The strings `us` are on the stack. -/
structure Judged (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (x : BlockHeader) (R : List (Word × Nat)) (d : Nat) (us : List Text)
    (r : Nat → Word) (code : Word) (s v : Text) (m heap : Memory) : Prop where
  /-- The strings. -/
  now : Inside p lib H cell x R d (us ++ [v, s]) r m heap
  /-- The reason. -/
  one : s.at_ = r 12 + 8#64
  /-- The message. -/
  two : v.at_ = r 12 + 40#64
  /-- Both are short. -/
  small : s.size + 1 ≤ 57344 ∧ v.size + 1 ≤ 57344
  /-- The mode of the state is `M_INVALID`. -/
  mode : readLE heap (r 12) 4 = 1#64
  /-- The code. -/
  result : readLE heap (r 12 + 4#64) 4 = code

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log code : Word}
  {R : List (Word × Nat)} {d e cost : Nat} {us vs : List Text} {s v : Text} {r w : Nat → Word}
  {m heap out : Memory}

/-- A call may have changed the state and the stack below the frame. -/
theorem Inside.checked (h : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 12, 72) ∈ R)
    (step : Since H [] [(r 12, 72), (r 2 - 17792#64, 17248)] e heap out)
    (same : Frozen p heap out) : Inside p lib H cell x R (d + e) [] r m out := by
  have stack := site.stack
  have gap := site.stateGap.symm
  have whole : Since H [] R (d + e) m out :=
    h.texts.step.trans step (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, verdict, .refl⟩, List.forall_mem_singleton.mpr (.inl ⟨_, all, by region⟩)⟩)
  exact h.step site step same (by simp) (by
    simpa using ⟨⟨gap.mono_right (by region), gap.mono_right (by region)⟩, by region,
      by region⟩) (.start whole) (by simp)

/-- A call has rejected the state. -/
theorem Inside.judged (h : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 12, 72) ∈ R)
    (step : Since H [] [(r 12, 72), (r 2 - 17792#64, 17248)] e heap out)
    (same : Frozen p heap out) (rejected : RejectedState p H (r 12) code heap out)
    (short : ShortState (r 12) out) :
    ∃ s v, Judged p lib H cell x R (d + e) [] r code s v m out := by
  have stack := site.stack
  have gap := site.stateGap.symm
  have whole : Since H [] R (d + e) m out :=
    h.texts.step.trans step (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, verdict, .refl⟩, List.forall_mem_singleton.mpr (.inl ⟨_, all, by region⟩)⟩)
  obtain ⟨s, v, one, two, small, small', texts⟩ :=
    (rejected.before h.texts.step).live short whole site.state.taken
  exact ⟨s, v, h.step site step same (by simp) (by
    simpa using ⟨⟨gap.mono_right (by region), gap.mono_right (by region)⟩, by region,
      by region⟩) texts (by simpa [one, two] using ⟨.inr (.inr (.inr rfl)),
        .inr (.inr (.inl rfl))⟩), one, two, ⟨small, small'⟩, rejected.mode, rejected.result⟩

/-- A step that keeps the bytes of the state. -/
theorem Judged.next (h : Judged p lib H cell x R d us r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m)
    (now : Inside p lib H cell x R e (vs ++ [v, s]) r m out)
    (stay : Copy heap out (r 12) (r 12) 72) :
    Judged p lib H cell x R e vs r code s v m out := by
  have object := site.state.object
  have mode := h.mode
  have result := h.result
  exact ⟨now, h.one, h.two, h.small, by rv_fact, by rv_fact⟩

/-- The state can be printed. -/
theorem Judged.arguments (h : Judged p lib H cell x R d us r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (w11 : w 11 = r 12) :
    LogCall.state.Arguments p H log c w heap := by
  have object := site.state.object
  have one := h.now.texts.live s (by simp)
  have two := h.now.texts.live v (by simp)
  rw [h.one, ← w11] at one
  rw [h.two, ← w11] at two
  exact ⟨by rw [w11]; region, _, _, _, _, h.small.1, h.small.2, one, two⟩

/-- The strings of the state are not on the stack. -/
theorem Judged.off (h : Judged p lib H cell x R d us r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) {b : Word}
    (part : Part (b, 32) (stackOf r)) : b ≠ v.at_ ∧ b ≠ s.at_ := by
  have gap := site.stateGap
  have state := site.state.object
  rw [h.one, h.two]
  constructor <;> rintro rfl
  · have := (gap.mono part).mono_right (by region : Part (r 12 + 40#64, 32) (r 12, 72))
    exact this (r 12 + 40#64) (by simp [Hits]) (by simp [Hits])
  · have := (gap.mono part).mono_right (by region : Part (r 12 + 8#64, 32) (r 12, 72))
    exact this (r 12 + 8#64) (by simp [Hits]) (by simp [Hits])

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
