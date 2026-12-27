import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.JudgedLog
import BtcLean.Impl.ISA.RV64.Chain.CheckBlockHeader

/-!
  # The proof of work in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `accept_checked`: a new header with a wrong proof of work is rejected.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory} {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function checks the proof of work of a new header. -/
theorem accept_checked (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 24 ≤ cost) (regs : Regs cell c r u) (u20 : u 20 = c + 2528#64)
    (u25 : u 25 = a) (u26 : u 26 = 4096#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 672#64, u, heap⟩ fun s =>
      P.pow.checkProofOfWork x.hash x.bits = true ∧ Reached (coreRV64AcceptBlockHeaderBase + 950#64)
          (fun v out => Regs cell c r v ∧ v 20 = c + 2528#64 ∧ v 26 = 4096#64 ∧
            Inside p lib H cell x R (d + 4) [] r m out ∧ FreshState p H (r 12) out) s ∨
        P.pow.checkProofOfWork x.hash x.bits ≠ true ∧
          Reached (coreRV64AcceptBlockHeaderBase + 152#64)
            (Refused p lib H cell R (d + 24) r 4#64 m) s := by
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have gap := site.stateGap
  have state := site.state.object
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code := now.frame.code
  have low : r 2 - 544#64 - 4720#64 = r 2 - 5264#64 := by
    rw [BitVec.sub_sub]
    rfl
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  have part : Part (r 2 - 5264#64, 4720) (r 2 - 17792#64, 17248) := by region
  rv_heap (leads_headerChecked (params := P.pow) (x := x) now.frame.host code.checks cover.header
    (by
      constructor <;> try simp only [↓readPut]
      case link => decide
      case stack => rw [low]; region
      case stackTaken => rw [low]; exact taken_part (now.under site) part
      case header => exact site.header.frozen now.same
      case params => exact (site.manager.frozen now.same).params.pow
      case state => exact fresh
      case stateGap => rw [low]; exact gap.mono (by region)
      case texts => exact code.headerTexts) (now.room site 4 (by omega)))
    with q out same keeps ⟨step, answer⟩
  rw [low] at step
  have step := step.parts (T := [(r 12, 72), (r 2 - 17792#64, 17248)]) (by
    simpa using ⟨.inl .refl, .inr part⟩)
  have regs : Regs cell c r q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  by_cases valid : P.pow.checkProofOfWork x.hash x.bits = true
  · rw [ite_eq_left (.inr valid)] at answer
    obtain ⟨yes, fresh⟩ := answer
    rv_run code' 950
    exact .done (.inl ⟨valid, rfl, regs, by rv_fact, by rv_fact,
      now.checked site all verdict step same, fresh⟩)
  · rw [ite_eq_right (by simpa using valid)] at answer
    obtain ⟨no, rejected, short⟩ := answer
    obtain ⟨s, v, judged⟩ := now.judged site all verdict step same rejected short
    rv_run code' 688
    exact (judged_first judged site cover all (by omega) regs).mono fun s done =>
      .inr ⟨valid, done⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
