import BtcLean.Impl.ISA.X86.Chain.Step.StepCalls
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyPush
import BtcLean.Impl.ISA.X86.Chain.Tip.TipEnd

/-!
  # Core's `ConnectTip` on x86-64 returns true

  Checked claims:
  * `leads_applyReturn`: the program checks its guard, restores the registers and returns.
  * `leads_applyDone`: the block is the new tip, and the function returns true.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes Connected
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e mode code : Word} {c k z n total : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g g0 : Flags} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program checks its guard, restores the registers and returns. -/
theorem leads_applyReturn {out : NodeClaim}
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us
      ⟨W.active, none, none, []⟩ W (applyParts r) n mid)
    (u4 : u 4 = r 4 - 1480#64) (u5 : u 5 = r 4 - 8#64) (df : Forward u) (enough : n ≤ total)
    (claim : ∀ q W' R' heap, (q 0).setWidth 8 = (u 13).setWidth 8 → Calm K W W' →
      VerdictAt (user p) H T.verdict mode code us heap →
        out q i W' R' (verdictParts T.verdict us) heap) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1325#64, u, g, mid, fs⟩
      (Handed H ⟨coreAMD64ConnectTipBase, r, g0, m, fs⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep (user p) H C.idle K total 1048576 V R
            (verdictParts T.verdict ts) (stackTop r) m out q heap i' V' R' E') := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨saved, later⟩ := state.base entry.ready.later
  obtain ⟨host, _, back, s5, s15, s14, s13, s12, s3, sg⟩ := saved
  obtain ⟨guard, guardFixed, _, _, _⟩ := host
  have code' := (entry.act.frozen later) .connectTip
  have link := entry.ready.link
  have top : RV64.Span (reads p) (r 4) 8 := entry.ready.top.read
  obtain ⟨tip, reason⟩ := state
  have done (q : Nat → Word) (one : (q 0).setWidth 8 = (u 13).setWidth 8) :=
    TipState.finish (q := q) (out := out) (S := applyParts r) (E := verdictParts T.verdict us)
      tip List.perm_append_comm apply_cover enough
        fun W' R' calm => claim q W' R' mid one calm reason
  have ⟨_, _, step⟩ := done (fun _ => u 13) rfl
  have keeps := step.moved.keeps
  clear tip step
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_keeps) df keeps
    (have ⟨W', R', step⟩ := done _ ?answer
    ⟨i, W', R', _, step⟩)
  case answer => simp [put, BitVec.setWidth_setWidth_of_le]

/-- The program returns true. The block is the new tip. -/
theorem leads_applyDone
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts { i with news := i.news + 1 } 0#64 0#64 us
      ⟨W.active, none, none, []⟩ W (applyParts r) n mid)
    (u4 : u 4 = r 4 - 1480#64) (u5 : u 5 = r 4 - 8#64) (df : Forward u) (enough : n ≤ total)
    (good : (u 13).setWidth 8 ≠ 0#8) (passes : fits V.active e)
    (active : W.active = V.active ++ [e]) (alike : Alike K V W) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1325#64, u, g, mid, fs⟩
      (Handed H ⟨coreAMD64ConnectTipBase, r, g0, m, fs⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep (user p) H C.idle K total 1048576 V R
            (verdictParts T.verdict ts) (stackTop r) m
              (Connected p H K T.verdict i V fits e) q heap i' V' R' E') :=
  leads_applyReturn entry state u4 u5 df enough fun _ _ _ _ one calm reason =>
    ⟨us, rfl, .inl ⟨rfl, by rwa [one], passes, calm.1.trans active, alike.trans calm.2, reason⟩⟩

end BtcLean.Impl.ISA.X86.Chain
