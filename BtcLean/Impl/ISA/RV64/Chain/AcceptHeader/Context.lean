import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.JudgedLog
import BtcLean.Impl.ISA.RV64.Chain.ContextualCheckBlockHeader

/-!
  # The rules of the branch in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `accept_context`: a new header that breaks a rule of its branch or of the clock is rejected.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function checks the header on top of the branch with the tip `y`. -/
theorem accept_context (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 30 ≤ cost) (regs : Regs cell c r u) (mem : y ∈ I.nodes)
    (small : I.nodes.length < 2 ^ 31) (u10 : u 10 = y) (u19 : u 19 = y)
    (u25 : u 25 = r 11 + 4#64) (u26 : u 26 = 4096#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 984#64, u, heap⟩ fun s =>
      (ContextRules P (I.branch y).headers x ∧ (∃ now, shows now ∧ futureTimeRule.Holds (now, x)) ∧
        Reached (coreRV64AcceptBlockHeaderBase + 1010#64) (fun v out => Regs cell c r v ∧
          v 19 = y ∧ v 20 = y + 40#64 ∧ v 25 = r 11 + 4#64 ∧
            Inside p lib H cell x R (d + 10) [] r m out ∧ FreshState p H (r 12) out) s) ∨
      ¬ContextRules P (I.branch y).headers x ∧ Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 30) r 4#64 m) s ∨
      (∃ now, shows now ∧ ¬futureTimeRule.Holds (now, x)) ∧
        Reached (coreRV64AcceptBlockHeaderBase + 152#64)
          (Refused p lib H cell R (d + 30) r 8#64 m) s := by
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have gap := site.stateGap
  have state := site.state.object
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code := now.frame.code
  have low : r 2 - 544#64 - 17248#64 = r 2 - 17792#64 := by
    rw [BitVec.sub_sub]
    rfl
  have branch := (site.index.entries y mem).frozen now.same
  have short := site.index.low y mem
  have code' := code.index .acceptBlockHeader
  rv_run code'
  rv_heap (leads_contextualCheckBlockHeader (P := P) (x := x) (last := I.head y)
    (rest := I.below y) (a := a) now.frame.host code.checks cover.context
    (by
      constructor <;> try simp only [↓readPut]
      case link => decide
      case stack => rw [low]; region
      case stackTaken => rw [low]; exact now.under site
      case header => exact site.header.frozen now.same
      case manager => exact site.manager.frozen now.same
      case state => exact fresh
      case stateGap => rw [low]; exact gap.mono (by region)
      case branch => exact branch
      case small => omega
      case texts => exact code.contextTexts) (now.room site 10 (by omega)))
    with q out same keeps ⟨step, answer⟩
  rw [low] at step
  have regs : Regs cell c r q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have refuse (code : Word)
      (answer : RejectedState p H (r 12) code heap out ∧ ShortState (r 12) out) :
      Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1570#64, q, out⟩
        (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
          (Refused p lib H cell R (d + 30) r code m)) := by
    obtain ⟨s, v, judged⟩ := now.judged site all verdict step same answer.1 answer.2
    exact judged_second judged site cover all (by omega) regs
  rcases answer with ⟨yes, fresh, rules, clock⟩ | ⟨no, answer, broken⟩ | ⟨no, answer, broken⟩
  · rv_run code' 1010
    exact .done (.inl ⟨rules, clock, rfl, regs, by rv_fact, by rv_fact, by rv_fact,
      now.checked site all verdict step same, fresh⟩)
  · rv_run code' 1570
    exact (refuse _ answer).mono fun s done => .inr (.inl ⟨broken, done⟩)
  · rv_run code' 1570
    exact (refuse _ answer).mono fun s done => .inr (.inr ⟨broken, done⟩)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
