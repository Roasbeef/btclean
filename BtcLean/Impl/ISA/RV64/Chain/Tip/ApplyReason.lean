import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.RV64.Chain.Tip.FailParts

/-!
  # The reason of the failure in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyReason`: the program writes the hash of the block and the verdict as strings and
    gets the logger.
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
  {R ts us : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program writes the hash of the block and the verdict as strings and gets the logger. -/
theorem leads_applyReason
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W (applyRest r) n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict)
    (enough : n + 4 * c ≤ applyRoom c z)
    (next : ∀ q heap us' ln nbs lr rbs, FailRegs r t cell q → q 10 = T.logger →
      q 9 = r 2 - 1296#64 → q 20 = r 2 - 1264#64 → q 21 = T.verdict → q 22 = 9679728#64 →
        StringAt p H (r 2 - 1296#64) ln nbs heap → StringAt p H (r 2 - 1264#64) lr rbs heap →
          LogNotes r heap →
            ApplyState p lib H C K T cell r m V R ts i 1#64 code us' f W (failOwn r nbs rbs)
              (n + 4 * c) heap → Later p m0 heap →
                Leads p lib ⟨coreRV64ConnectTipBase + 498#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 420#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have shown := (run.run.node.chain.entries e entry.known).shown
  rv_run code'
  refine leads_applyCall (X := [applyHash r])
    (rest := [applyLow r, applyWords r, applyName r, applyReason r, applyText r, applyCopy r,
      applyList r, applyStream r, (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 432#64) state (by fail_perm) (by rv_fact)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.calls.names ready entry.known (by region) (by rv_fact) (by rv_fact))
          (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
            fun fa q E heap q2 saves out state _ _ later => ?_
  obtain ⟨phase, rfl, _⟩ := out
  rw [phase] at state
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall (X := [(r 2 - 1328#64, 32), (r 2 - 1296#64, 32)])
    (rest := [applyLow r, applyWords r, applyReason r, applyText r, applyCopy r, applyList r,
      applyStream r, (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 446#64) state (by fail_perm) (by rv_fact)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.texts ready (by region) (by region) (by rv_fact) (by rv_fact))
          (fun _ _ _ _ ⟨_, _, _, _, _, apart⟩ => apart)
            fun fb q E heap q2 saves out state _ _ later => ?_
  obtain ⟨phase, ln, nbs, rfl, name, _⟩ := out
  rw [phase] at state
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyJudge (X := [(r 2 - 1264#64, 32)])
    (rest := (applyName r :: nbs) ++ [applyHash r, applyLow r, applyWords r, applyText r,
      applyCopy r, applyList r, applyStream r, (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)])
    (found := fun f' _ E mode' code'' heap => ∃ lr rbs, E = (r 2 - 1264#64, 32) :: rbs ∧
      StringAt p H (r 2 - 1264#64) lr rbs heap ∧ f' = f ∧ mode' = 1#64 ∧ code'' = code)
    entry (ret := coreRV64ConnectTipBase + 462#64) state (by fail_perm) (by rv_fact)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready reason =>
        entry.logs.reasons ready (by region) reason (by rv_fact) (by rv_fact))
          (fun _ _ _ _ ⟨rfl, lr, rbs, us', form, text, reason, apart⟩ =>
            ⟨_, us', 1#64, code, form, reason, apart, lr, rbs, rfl, text, rfl, rfl, rfl⟩)
            fun _ q E us' _ _ heap q2 saves ⟨lr, rbs, form, text, phase, modes, codes⟩ marked still
              _
              later => ?_
  subst form phase modes codes
  replace name := name.settled (still.copies (r 2 - 1296#64, 32) (by simp))
    fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 490
  refine leads_pause (known := fun fin =>
    Changes [(r 2 - 1376#64, 32)] heap fin ∧ LogNotes r fin)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ fun fin ⟨step, notes⟩ => ?_
  have words := marked.1.owned (b := applyWords r) (by simp)
  have noted : Since H [] [(r 2 - 1376#64, 32)] 0 heap fin :=
    .changes step (List.forall_mem_singleton.mpr
      (used_part words (show Part (r 2 - 1376#64, 32) (r 2 - 1744#64, 416) by region)))
  have state := marked.stored step (List.forall_mem_singleton.mpr
    ⟨(show Owned p.readable p.writable 8 (r 2 - 1376#64, 32) by region).write, applyWords r,
      by simp, by region⟩)
  have later : Later p m0 fin := (state.base entry.ready.later).2
  replace name : StringAt p H (r 2 - 1296#64) ln nbs fin :=
    name.since noted (marked.1.owned (b := applyName r) (by simp))
      (List.forall_mem_singleton.mpr (by region))
  replace text : StringAt p H (r 2 - 1264#64) lr rbs fin :=
    text.since noted (marked.1.owned (b := applyReason r) (by simp))
      (List.forall_mem_singleton.mpr (by region))
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 498#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.log ready) fun q heap q2 saves found state still _ later => ?_
  replace name : StringAt p H (r 2 - 1296#64) ln nbs heap :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  replace text : StringAt p H (r 2 - 1264#64) lr rbs heap :=
    text.settled (still.copies (r 2 - 1264#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  have copy : Copy fin heap (r 2 - 1744#64) (r 2 - 1744#64) 416 :=
    still.copies (applyWords r) (by simp)
  have ⟨one, two, three, four⟩ := notes
  refine next q heap us' ln nbs lr rbs ⟨q2, by rv_fact, by rv_fact, by rv_keeps⟩ found
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) name text
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_ later
  rw [show n + 4 * c = n + c + c + c + c by omega]
  exact state.perm (by fail_perm)

end BtcLean.Impl.ISA.RV64.Chain
