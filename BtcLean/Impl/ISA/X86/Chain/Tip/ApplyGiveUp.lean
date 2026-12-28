import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyDone
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # The end of `ConnectTip` for a rejected block on x86-64

  Checked claims:
  * `leads_applyGiveUp`: the program destroys the view, gives its reference to the block back and
    returns false.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e b t code : Word}
  {c k z n : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g g0 : Flags} {i : Stage}
  {V W : ChainView} {R ts us : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The program returns false. The block stays marked, and the active chain is as before. -/
theorem leads_applyGiveUp
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us
      ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ W (applyRest r) n mid)
    (regs : FailRegs r t u) (real : t ≠ 0#64)
    (failed : TipFailed K V e W) (bad : code ≠ 5#64) (unfit : ¬fits V.active e)
    (enough : n + 2 * c ≤ applyRoom c z) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1301#64, u, g, mid, fs⟩
      (Handed H ⟨coreAMD64ConnectTipBase, r, g0, m, fs⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep (user p) H C.idle K (applyRoom c z) 1048576 V R
            (verdictParts T.verdict ts) (stackTop r) m (Connected p H K T.verdict i V fits e) q
              heap i' V' R' E') := by
  have ⟨u4, u5, u3, u15, df⟩ := regs
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyCall entry (X := []) (rest := applyRest r) state (.refl _) (by simp)
    (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.destroys (l := ⟨(applyView r).1, none⟩) ready rfl
      (by x_fact))
    (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
    fun f' q g E heap q4 saves forward _ ⟨phase, same, _⟩ state _ => ?_
  subst phase same
  replace state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us
      ⟨V.active, none, applyHeld e b t, []⟩ W (applyParts r) (n + c) heap := state
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have q3 : q 3 = t := by x_fact
  have q5 : q 5 = r 4 - 8#64 := by x_fact
  x_run code'
  rw [ite_eq_right real]
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.drops (h := ⟨e, b, t, 1⟩) ready rfl Nat.one_pos (by x_fact))
    fun q' g' heap q4' saves' forward' _ _ state _ => ?_
  replace state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us
      ⟨W.active, none, none, []⟩ W (applyParts r) (n + c + c) heap := by
    rw [failed.1]
    exact state
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have q5' : q' 5 = r 4 - 8#64 := by x_fact
  x_run code' 1325
  refine leads_applyReturn (W := W) (g0 := g0) entry state q4' (by x_fact) (by x_fact) (by omega)
    fun _ W' _ _ zero calm reason => ⟨us, rfl, .inr ⟨rfl, ?_, unfit,
      calm.1.trans failed.1, by rw [calm.2.tips, failed.2.1],
      fun a mem other => (calm.2.flags a mem).trans (failed.2.2.1 a mem other), ?_,
      code, bad, reason⟩⟩
  · rw [zero]
    rfl
  · have same := calm.2.flags e entry.known
    have bit := failed.2.2.2
    bv_decide

end BtcLean.Impl.ISA.X86.Chain
