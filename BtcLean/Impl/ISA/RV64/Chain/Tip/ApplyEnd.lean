import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyPush
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipEnd

/-!
  # The return of Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyReturn`: the program restores the registers and returns the value in S1.
  * `leads_applyDone`: the program returns true. The block is the tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e g : Word}
  {c k z n total : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The program restores the registers and returns the value in S1. -/
theorem leads_applyReturn {out : NodeClaim}
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us
      ⟨W.active, none, none, []⟩ W (applyParts r) n mid)
    (regs : ApplyLast cell r g u) (enough : n ≤ total)
    (claim : ∀ q W' R' heap, q 10 = g → Calm K W W' → VerdictAt p H T.verdict mode code us heap →
      out q i W' R' (verdictParts T.verdict us) heap) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1096#64, u, mid⟩
      (Handed H ⟨coreRV64ConnectTipBase, r, m⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep p H C.idle K total 1048576 V R (verdictParts T.verdict ts) r m
            out q heap i' V' R' E') := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u9, u25, kept⟩ := regs
  have ⟨saved, later⟩ := state.base entry.ready.later
  obtain ⟨host, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := (entry.act.frozen later) .connectTip
  have link := entry.ready.link
  obtain ⟨tip, reason⟩ := state
  have done (q : Nat → Word) (one : q 10 = g) := TipState.finish (q := q) (out := out) tip
      (List.perm_append_comm (l₁ := applyParts r)) apply_cover enough
        fun W' R' calm => claim q W' R' mid one calm reason
  have ⟨_, _, step⟩ := done (fun _ => g) rfl
  have keeps := step.moved.keeps
  clear tip step
  rv_run code'
  rv_run code'
  exact handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps
    (have ⟨W', R', step⟩ := done _ (by rv_fact)
    ⟨_, W', R', _, step⟩)

/-- The program returns true. The block is the new tip. -/
theorem leads_applyDone
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts { i with news := i.news + 1 } 0#64 0#64 us
      ⟨W.active, none, none, []⟩ W (applyParts r) n mid)
    (regs : ApplyLast cell r g u) (enough : n ≤ total) (good : g ≠ 0#64) (passes : fits V.active e)
    (active : W.active = V.active ++ [e]) (alike : Alike K V W) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1096#64, u, mid⟩
      (Handed H ⟨coreRV64ConnectTipBase, r, m⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep p H C.idle K total 1048576 V R (verdictParts T.verdict ts) r m
            (Connected p H K T.verdict i V fits e) q heap i' V' R' E') :=
  leads_applyReturn entry state regs enough fun _ _ _ _ one calm reason =>
    ⟨us, rfl, .inl ⟨rfl, by rwa [one], passes, calm.1.trans active, alike.trans calm.2, reason⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
