import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Calls
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Judged
import BtcLean.Impl.ISA.X86.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.X86.Chain.ContextualCheckBlockHeader

/-!
  # The calls of the header checks in `AcceptBlockHeader` of Core on x86-64

  The theorems speak of the memory `heap` before the store of the return address.

  Checked claims:
  * `Inside.work`: the call of `CheckBlockHeader`.
  * `Inside.context`: the call of `ContextualCheckBlockHeader`.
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
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log y : Word}
  {R : List (Word × Nat)} {d : Nat} {r u w : Nat → Word} {m heap old : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The local variables survive a check. -/
private theorem beside (h : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) {e : Nat} {out : Memory}
    (step : Since H [] [(r 2, 72), floor r] e heap out) :
    Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 := by
  have stack := site.stack
  exact h.locals site step (by simp) (by
    simpa using ⟨site.stateGap.symm.mono_right (by region), by region⟩)

section
variable (now : Inside p H fs x R d [] r m heap) (site : Site p lib H P genesis I x fs a c r m)
  (cover : Cover p lib H shows log c) (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R)
  (fresh : FreshState (user p) H (r 2) heap) (push : Changes [AcceptHeader.deep r] heap old)
  (link : Canonical (readLE old (w 4) 8)) (df : Forward w) (w4 : w 4 = r 4 - 240#64)
  (w7 : w 7 = r 6) (w6 : w 6 = r 2)

include now site cover all verdict fresh push link df w4 w7 w6

/-- The call of `CheckBlockHeader`. -/
theorem Inside.work (few : d + 4 ≤ acceptCost I) (w2 : w 2 = a) (w1 : (w 1).setWidth 8 ≠ 0#8) :
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase, w, g, old, fs⟩
      (Handed H ⟨coreAMD64CheckBlockHeaderBase, w, g, old, fs⟩ [(r 2, 72), floor r] fun q out =>
        Frozen (user p) old out → Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 ∧
          (P.pow.checkProofOfWork x.hash x.bits = true ∧ (q 0).setWidth 8 = 1#8 ∧
              Inside p H fs x R (d + 4) [] r m out ∧ FreshState (user p) H (r 2) out ∨
            P.pow.checkProofOfWork x.hash x.bits ≠ true ∧ (q 0).setWidth 8 = 0#8 ∧
              ∃ s v, Judged p H fs x R (d + 4) [] r 4#64 s v m out)) := by
  obtain ⟨now, state, locals⟩ := now.pushed site all push
  have fresh := now.fresh site fresh state
  have stack := site.stack
  have gap := site.stateGap
  have code := now.frame.code
  have low : r 4 - 240#64 - 4424#64 = r 4 - 4664#64 := by
    rw [BitVec.sub_sub]
    rfl
  have part : Part (r 4 - 4664#64, 4424) (floor r) := by region
  refine (leads_checkBlockHeader (params := P.pow) (x := x) site.host code.checks cover.header
    (by
      constructor
      case link => exact link
      case forward => exact df
      case top => rw [w4]; region
      case stack => rw [w4, low]; region
      case stackTaken => rw [w4, low]; exact taken_part (now.under site) (by region)
      case header => exact w7 ▸ site.header.frozen now.same
      case params => exact w2 ▸ (site.manager.frozen now.same).params.pow
      case state => exact w6 ▸ fresh
      case stateGap => rw [w4, w6, low]; exact gap.mono (by region)
      case texts => exact code.headerTexts) (now.room site 4 few)).mono ?_
  rintro t ⟨back, _, step, answer⟩
  rw [w6, w4, low] at step
  rw [w6] at answer
  have step := step.parts (T := [(r 2, 72), floor r]) (by simpa using ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, fun same => ⟨copy_trans (beside now site step) locals, ?_⟩⟩
  by_cases valid : P.pow.checkProofOfWork x.hash x.bits = true
  · rw [ite_eq_left (.inr valid)] at answer
    exact .inl ⟨valid, answer.1, now.checked site all verdict step same, answer.2⟩
  · rw [ite_eq_right (by simpa [w1] using valid)] at answer
    exact .inr ⟨valid, answer.1, now.judged site all verdict step same answer.2.1 answer.2.2⟩

/-- The call of `ContextualCheckBlockHeader`. The previous header is in the node `y`. -/
theorem Inside.context (few : d + 10 ≤ acceptCost I) (mem : y ∈ I.nodes)
    (apart : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (w1 : w 1 = c) (w8 : w 8 = y + 40#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase, w, g, old, fs⟩
      (Handed H ⟨coreAMD64ContextualCheckBlockHeaderBase, w, g, old, fs⟩ [(r 2, 72), floor r]
        fun q out => Frozen (user p) old out → Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 ∧
          ContextOutcome P shows ((I.branch y).headers) x
            (Inside p H fs x R (d + 10) [] r m out ∧ FreshState (user p) H (r 2) out)
            (fun code => ∃ s v, Judged p H fs x R (d + 10) [] r code s v m out) (q 0)) := by
  obtain ⟨now, state, locals⟩ := now.pushed site all push
  have fresh := now.fresh site fresh state
  have stack := site.stack
  have gap := site.stateGap
  have code := now.frame.code
  have index := now.index site apart
  have low : r 4 - 240#64 - 17208#64 = r 4 - 17448#64 := by
    rw [BitVec.sub_sub]
    rfl
  have part : Part (r 4 - 17448#64, 17208) (floor r) := by region
  refine (leads_contextualCheckBlockHeader (P := P) (a := a) (x := x) (last := I.head y)
    (rest := I.below y) site.host code.checks cover.context (by
      constructor
      case link => exact link
      case forward => exact df
      case top => rw [w4]; region
      case stack => rw [w4, low]; region
      case stackTaken => rw [w4, low]; exact now.under site
      case header => exact w7 ▸ site.header.frozen now.same
      case manager => exact w1 ▸ site.manager.frozen now.same
      case branch => exact w8 ▸ index.entries y mem
      case small =>
        have := index.low y mem
        have := site.more
        omega
      case state => exact w6 ▸ fresh
      case stateGap => rw [w4, w6, low]; exact gap.mono (by region)
      case ones => exact code.ones
      case texts => exact code.contextTexts
      case reasons => exact code.contextReasons) (now.room site 10 few)).mono ?_
  rintro t ⟨back, _, step, answer⟩
  rw [w6, w4, low] at step
  rw [w6] at answer
  have step := step.parts (T := [(r 2, 72), floor r]) (by simpa using ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, fun same => ⟨copy_trans (beside now site step) locals, ?_⟩⟩
  rcases answer with ⟨yes, fresh, rules, early⟩ | ⟨no, ⟨bad, short⟩, why⟩ | ⟨no, ⟨bad, short⟩, why⟩
  · exact .inl ⟨yes, ⟨now.checked site all verdict step same, fresh⟩, rules, early⟩
  · exact .inr (.inl ⟨no, now.judged site all verdict step same bad short, why⟩)
  · exact .inr (.inr ⟨no, now.judged site all verdict step same bad short, why⟩)

end

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
