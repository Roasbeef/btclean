import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StateInvalid.Frame
import BtcLean.Impl.ISA.X86.Chain.StringAssign

/-!
  # The state while `ValidationState::Invalid` writes its strings on x86-64

  The function needs 16 bytes more of the stack than the other calls of a
  reject path. The structure `Deep` says that they are there.

  Checked claims:
  * `written`: a string that is copied into the state joins the others.
  * `still`: the strings survive a store on the stack of the function.
  * `leads_written`: the call of `_M_assign` inside the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Invalid

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 m heap : Memory}
  {w : Nat → Word} {f : Flags} {fs sp st a b d code : Word} {n c : Nat} {bs : List (Word × Nat)}
  {R : List (Word × Nat)} {x : Text} {ts : List Text}

/-- The stack below `sp` for a call of `ValidationState::Invalid`. The state is
at `st` and the two strings are at `a` and `b`. -/
structure Deep (p : Permissions) (H : Heap (UserData p)) (R : List (Word × Nat))
    (sp st a b : Word) (m1 : Memory) : Prop where
  /-- The stack for the called functions. -/
  stack : Owned (reads p) (writes p) 16 (sp - 4288#64, 4288)
  /-- It is in use. -/
  taken : H.Owned m1 (sp - 4288#64) 4288
  /-- It may change. -/
  inside : ∃ r ∈ R, Part (sp - 4288#64, 4288) r
  /-- The reason is not on it. -/
  one : Apart (sp - 4288#64, 4288) (a, 32)
  /-- Neither is the message. -/
  two : Apart (sp - 4288#64, 4288) (b, 32)
  /-- Neither is the state. -/
  state : Apart (sp - 4288#64, 4288) (st, 72)

/-- A string that is copied into the state joins the others. -/
theorem written (h : Recording (user p) H R st code c ts m1 m)
    (step : Since H [] [(d, 32), (sp - 4288#64, 4288)] 1 m heap)
    (string : StringAt (user p) H d n bs heap) (new : ∀ q ∈ bs, Unused H m q)
    (stateTaken : H.Owned m1 st 72) (taken : H.Owned m1 d 32) (off : Apart (d, 32) (st, 8))
    (gap : Apart (sp - 4288#64, 4288) (st, 72))
    (inside : ∃ r ∈ R, Part (d, 32) r) (stackIn : ∃ r ∈ R, Part (sp - 4288#64, 4288) r)
    (offs : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (sp - 4288#64, 4288) (t.at_, 32)) :
    Recording (user p) H R st code (c + 1) (⟨d, n, bs⟩ :: ts) m1 heap := by
  obtain ⟨mode, result, texts⟩ := h
  have copy := step.copy ((texts.step.owned stateTaken).head 8 (by decide)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨off, gap.mono_right (.head (by decide))⟩)
  refine ⟨by x_fact, by x_fact, texts.push step ?_ ?_ string new taken fun u mem => (offs u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => offs u mem

/-- The strings survive a store on the stack of the function. -/
theorem still (h : Recording (user p) H R st code c ts m1 m)
    (stores : Changes [(sp - 4288#64, 4288)] m heap) (stackTaken : H.Owned m1 (sp - 4288#64) 4288)
    (gap : Apart (sp - 4288#64, 4288) (st, 72)) (stackIn : ∃ r ∈ R, Part (sp - 4288#64, 4288) r)
    (offs : ∀ t ∈ ts, Apart (sp - 4288#64, 4288) (t.at_, 32)) :
    Recording (user p) H R st code c ts m1 heap := by
  obtain ⟨mode, result, texts⟩ := h
  have step : Since H [] [(sp - 4288#64, 4288)] 0 m heap :=
    .changes stores (by simpa using texts.step.owned stackTaken)
  exact ⟨by x_fact, by x_fact, texts.quiet step (by simpa using stackIn) (by simpa using offs)⟩

/-- The call of `_M_assign` that copies the string `x` to `d` inside the state. -/
theorem leads_written (host : Host p lib fs) (linked : Linked p CoreBlockAMD64.image m)
    (heaps : lib.Covers (heapLibrary (native H))) (link : Canonical (readLE m (w 4) 8))
    (df : Forward w) (low : Part (w 4 - 4184#64, 4192) (sp - 4288#64, 4288))
    (stack : Owned (reads p) (writes p) 16 (w 4 - 4184#64, 4184))
    (top : Shown (reads p) 8 (w 4, 8))
    (record : Recording (user p) H R st code c ts m1 m) (mem : x ∈ ts)
    (stackTaken : H.Owned m1 (sp - 4288#64) 4288)
    (stackIn : ∃ r ∈ R, Part (sp - 4288#64, 4288) r)
    (stateTaken : H.Owned m1 st 72) (stateGap : Apart (sp - 4288#64, 4288) (st, 72))
    (off : Apart (d, 32) (st, 8))
    (own : Owned (reads p) (writes p) 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (sp - 4288#64, 4288) (d, 32))
    (empty : readLE m d 8 = d + 16#64) (source : Owned (reads p) (writes p) 8 (x.at_, 32))
    (offs : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (sp - 4288#64, 4288) (t.at_, 32))
    (small : x.size + 1 ≤ 57344) (room : ∃ j, H.room m (j + 1))
    (w7 : w 7 = d) (w6 : w 6 = x.at_) :
    Leads p lib ⟨coreAMD64StringAssignBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringAssignBase, w, f, m, fs⟩ [(d, 32), (w 4 - 4184#64, 4184)]
        fun _ heap => Since H [] [(d, 32), (w 4 - 4184#64, 4184)] 1 m heap ∧
          ∃ t : Text, t.at_ = d ∧ t.size = x.size ∧
            Recording (user p) H R st code (c + 1) (t :: ts) m1 heap) := by
  have head : Part (w 4 - 4184#64, 4184) (sp - 4288#64, 4288) := .trans (.head (by decide)) low
  refine (leads_assign (n := x.size) host link stack top ?_ ?_ linked heaps df).mono ?_
  · exact taken_part (record.texts.step.owned stackTaken) low
  · rw [w7, w6]
    exact (record.texts.source mem own taken (s := (sp - 4288#64, 4288)) stackTaken gap empty source
      (offs x mem).2 (offs x mem).1 small room).part low
  rintro s ⟨back, _, step, bs, string, new⟩
  rw [w7] at step string
  have wide : Since H [] [(d, 32), (sp - 4288#64, 4288)] 1 m s.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr head⟩)
  exact ⟨back, step.keeps, step, ⟨d, x.size, bs⟩, rfl, rfl,
    written record wide string new stateTaken taken off stateGap inside stackIn offs⟩

end BtcLean.Impl.ISA.X86.Chain.Invalid
