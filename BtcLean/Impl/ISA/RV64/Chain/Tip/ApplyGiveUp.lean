import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyEnd
import BtcLean.Impl.ISA.RV64.Chain.Tip.FailParts

/-!
  # The return of Core's `ConnectTip` on RV64 after a rejected block

  Checked claims:
  * `leads_applyGiveUp`: the program returns its reference to the block and returns false. The entry
    of the block is a failed one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t code : Word}
  {c k z n : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program returns its reference to the block and returns false. -/
theorem leads_applyGiveUp
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us
      ⟨V.active, none, applyHeld e b t, []⟩ W (applyParts r) n mid)
    (later : Later p m0 mid) (regs : FailRegs r t cell u) (real : t ≠ 0#64)
    (failed : TipFailed K V e W) (bad : code ≠ 5#64) (unfit : ¬fits V.active e)
    (enough : n + c ≤ applyRoom c z) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1080#64, u, mid⟩
      (Handed H ⟨coreRV64ConnectTipBase, r, m⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep p H C.idle K (applyRoom c z) 1048576 V R
            (verdictParts T.verdict ts) r m (Connected p H K T.verdict i V fits e) q heap i' V' R'
              E') := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u18, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  rw [ite_eq_right real]
  rv_run code' 897296
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1094#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) enough (fun _ _ _ ready =>
      entry.calls.drops (h := ⟨e, b, t, 1⟩) ready rfl Nat.one_pos (by rv_fact))
      fun q heap q2 saves _ state _ _ later => ?_
  have q25 : q 25 = cell := by rv_fact
  have keeps : Keeps [3, 4] q r := by rv_keeps
  have code' := (entry.act.frozen later) .connectTip
  replace state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us
      ⟨W.active, none, none, []⟩ W (applyParts r) (n + c) heap := by
    rw [failed.1]
    exact state
  rv_run code' 1096
  refine leads_applyReturn (W := W) (g := 0#64) entry state
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ enough
      fun _ W' _ _ zero calm reason => ⟨us, rfl, .inr ⟨rfl, zero, unfit,
        calm.1.trans failed.1, by rw [calm.2.tips, failed.2.1],
        fun a mem other => (calm.2.flags a mem).trans (failed.2.2.1 a mem other), ?_,
        code, bad, reason⟩⟩
  have same := calm.2.flags e entry.known
  have bit := failed.2.2.2
  bv_decide

end BtcLean.Impl.ISA.RV64.Chain
