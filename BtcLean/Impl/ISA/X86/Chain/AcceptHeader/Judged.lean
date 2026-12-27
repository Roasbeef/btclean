import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Refused

/-!
  # A state that a check rejected, in `AcceptBlockHeader` of Core on x86-64

  If `CheckBlockHeader` or `ContextualCheckBlockHeader` rejects the header, the function prints
  the state and the block hash into the log and returns false. The strings of the state stay
  where they are.

  Checked claims:
  * `Inside.judged`: the strings of the rejected state join the strings of the function.
  * `Inside.refused`: they leave the function in the rejected state.
  * `judged_end`: the function returns false.
  * `message_end`: so does the end of the message.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log code : Word}
  {R : List (Word × Nat)} {d e : Nat} {r u w : Nat → Word} {m heap out : Memory}
  {shows : Nat → Prop} {g : Flags} {s t : Text}

/-- The stack for the functions that check the header. -/
abbrev floor (r : Nat → Word) : Word × Nat := (r 4 - 17448#64, 17216)

/-- The state is rejected with the code `code`. Its message is `s` and its reason is `t`. -/
def Judged (r : Nat → Word) (code : Word) (s t : Text) (m : Memory) : Prop :=
  s.at_ = r 2 + 40#64 ∧ t.at_ = r 2 + 8#64 ∧ s.size + 1 ≤ 57344 ∧ t.size + 1 ≤ 57344 ∧
    readLE m (r 2) 4 = 1#64 ∧ readLE m (r 2 + 4#64) 4 = code

/-- The state is still rejected if its bytes are the same. -/
theorem Judged.copied (h : Judged r code s t heap) (copy : Copy heap out (r 2) (r 2) 72) :
    Judged r code s t out := by
  obtain ⟨s1, t1, small, small', mode, result⟩ := h
  exact ⟨s1, t1, small, small', by x_fact, by x_fact⟩

/-- A check has rejected the state. -/
theorem Inside.judged (h : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R)
    (step : Since H [] [(r 2, 72), floor r] e heap out) (same : Frozen (user p) heap out)
    (rejected : RejectedState (user p) H (r 2) code heap out) (short : ShortState (r 2) out) :
    ∃ s t : Text, Judged r code s t out ∧ Inside p H fs x R (d + e) [s, t] r m out := by
  have stack := site.stack
  have gap := site.stateGap.symm
  have since : Since H [] R (d + e) m out := h.texts.step.trans step (by simp) (by
    simpa using ⟨.inl ⟨_, _, verdict, .refl⟩, .inl ⟨_, _, all, by region⟩⟩)
  obtain ⟨t, s, t1, s1, small, small', texts⟩ :=
    (rejected.before h.texts.step).live short since site.state.taken
  refine ⟨s, t, ⟨s1, t1, small', small, rejected.mode, rejected.result⟩, ?_⟩
  exact h.step site step same (by simp) (by
    simpa using ⟨⟨gap.mono_right (by region), gap.mono_right (by region)⟩, by region, by region⟩)
    texts (by simpa using ⟨.inr (.inr (.inr s1)), .inr (.inr (.inl t1))⟩)

/-- The function returns false. -/
theorem Inside.refused (h : Inside p H fs x R d [s, t] r m out) (judged : Judged r code s t out)
    (w0 : w 0 = 0#64) (rest : Rest r w) : Refused p H fs R d r code m w out := by
  obtain ⟨s1, t1, _, _, mode, result⟩ := judged
  exact ⟨w0, rest, h.frame, h.same, h.texts.step, h.texts.rejected t1 s1 mode result⟩

set_option maxRecDepth 65536 in
/-- The function returns false. -/
theorem judged_end (now : Inside p H fs x R d [s, t] r m heap) (judged : Judged r code s t heap)
    (rest : Rest r u) (few : d ≤ e) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 387#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Refused p H fs R e r code m)) := by
  obtain ⟨u4, u5, df⟩ := rest
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 198
  exact reached ((now.less few).refused judged (by x_fact) ⟨by x_fact, by x_fact, by x_fact⟩)

set_option maxRecDepth 65536 in
/-- The end of the message. The strings `h` with the hash and `v` with the state go back. -/
theorem message_end {h v : Text} (now : Inside p H fs x R d [h, v, s, t] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (judged : Judged r code s t heap) (few : d ≤ e)
    (h1 : h.at_ = r 4 - 136#64) (v1 : v.at_ = r 4 - 104#64) (u4 : u 4 = r 4 - 248#64)
    (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = r 4 - 104#64) (u13 : u 13 = r 4 - 136#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1070#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Refused p H fs R e r code m)) := by
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.drop (us := []) site cover all (at_ := h1) (w4 := by x_fact)
    (w7 := by x_fact)) with q1 out1 same1
    keeps1 ⟨next1, stay1, _⟩
  have now := next1 same1
  have judged := judged.copied stay1
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.drop (us := []) site cover all (at_ := v1) (w4 := by x_fact)
    (w7 := by x_fact)) with q2 out2 same2
    keeps2 ⟨next2, stay2, _⟩
  have now := next2 same2
  have judged := judged.copied stay2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 198
  exact reached ((now.less few).refused judged (by x_fact) ⟨by x_fact, by x_fact, by x_fact⟩)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
