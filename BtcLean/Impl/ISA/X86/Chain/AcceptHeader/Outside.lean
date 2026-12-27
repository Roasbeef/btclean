import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Refused

/-!
  # Changes of the index inside `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `Inside.other`: the frame and the block hash survive changes outside the frame.
  * `Inside.restart`: the changes can be counted from the current memory.
  * `Refused.earlier`: a rejection is also one for an earlier memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeaderIndex Since Unused)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c code : Word}
  {R S T : List (Word × Nat)} {d e cost : Nat} {r v : Nat → Word} {m mid heap out : Memory}

/-- A step that changes the stack below the frame or places outside the frame. -/
theorem Inside.other (h : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m)
    (step : Since H [] S e heap out) (same : Frozen (user p) heap out)
    (inside : ∀ q ∈ S, (∃ s ∈ R, Part q s) ∨ Unused H m q)
    (gap : ∀ q ∈ S, Part q (AcceptHeader.deep r) ∨ Apart (wholeOf r) q) :
    Inside p H fs x R (d + e) [] r m out := by
  have stack := site.stack
  refine h.step site step same (by simp) (fun q mem => ?_)
    (.start (h.texts.step.trans step (by simp) inside)) (by simp)
  rcases gap q mem with part | gap
  · exact ⟨Apart.mono (by region) part, Apart.mono (by region) part⟩
  · exact ⟨gap.symm.mono_right (by region), gap.symm.mono_right (by region)⟩

/-- Count the changes from the current memory. -/
theorem Inside.restart (h : Inside p H fs x R d [] r m heap) :
    Inside p H fs x S 0 [] r heap heap :=
  .start { h.frame with link := rfl } .refl h.hash .refl

/-- A rejection is also one for an earlier memory. -/
theorem Refused.earlier (h : Refused p H fs S e r code mid v heap)
    (step : Since H [] R d m mid) (same : Frozen (user p) m mid)
    (back : readLE mid (r 4) 8 = readLE m (r 4) 8)
    (inside : ∀ q ∈ S, ∃ s ∈ R, Part q s) :
    Refused p H fs R (d + e) r code m v heap := by
  obtain ⟨zero, regs, frame, later, since, rejected⟩ := h
  exact ⟨zero, regs, { frame with link := frame.link.trans back }, same.trans later,
    step.trans since (by simp) fun q mem => .inl (inside q mem), rejected.before step⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
