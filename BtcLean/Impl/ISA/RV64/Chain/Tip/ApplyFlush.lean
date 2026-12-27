import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyMerge

/-!
  # The write of the state in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyFlush`: the program counts the time and calls `FlushStateToDisk`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List HeldBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t g : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program adds the time to the counter and asks for the log. -/
private theorem flush_count
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 21 = T.verdict →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + 3 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1804#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1754#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1762#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
      fun q heap q2 saves _ state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  clear saves
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have chainman := node.chain.chainman
  have fields := node.chain.fields
  have slot : 1768#64 ∈ timeSlots := by decide
  have timer := state.timer entry slot
  rv_run code' 1780
  refine leads_pause (known := Changes [(K.chainman + 1768#64, 8)] heap) (by region)
    fun fin step => ?_
  replace state := state.tick entry slot step
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1788#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1800#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 1804
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q heap regs q21 state later

set_option maxRecDepth 65536 in
/-- The program calls `FlushStateToDisk`. -/
private theorem flush_store
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 0#64 0#64 us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict)
    (none : f.layer = none) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q heap us, ApplyRegs K T cell r e b t q → q 9 ≠ 0#64 →
      ApplyState p lib H C K T cell r m V R ts i 0#64 0#64 us f W own (n + c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1822#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1804#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyJudge entry (ret := coreRV64ConnectTipBase + 1816#64) (X := [])
    (found := fun f' q E mode code _ =>
      E = [] ∧ f' = f ∧ q 10 ≠ 0#64 ∧ mode = 0#64 ∧ code = 0#64)
      state (.refl _) (by rv_fact) (by rv_fact; rfl) (by decide) enough
        (fun _ _ _ ready reason => entry.calls.stores ready none (by rv_fact) (by rv_fact)
          (by rv_fact) (by rv_fact) reason) ?_ ?_
  · rintro f' q F heap ⟨phase, good, us, rfl, reason⟩
    exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl, phase, good, rfl, rfl⟩
  · rintro f' q E us mode code heap q2 saves ⟨rfl, rfl, good, rfl, rfl⟩ state _ _ later
    have code' := (entry.act.frozen later) .connectTip
    rv_run code' 1822
    rw [ite_eq_right good]
    exact next _ heap us (by apply_regs) good state later

set_option maxRecDepth 65536 in
/-- The program adds the time to the counter and asks for the log again. -/
private theorem flush_again
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 9 = g →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + 3 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1872#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1822#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1830#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
      fun q heap q2 saves _ state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  clear saves
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have chainman := node.chain.chainman
  have fields := node.chain.fields
  have slot : 1776#64 ∈ timeSlots := by decide
  have timer := state.timer entry slot
  rv_run code' 1848
  refine leads_pause (known := Changes [(K.chainman + 1776#64, 8)] heap) (by region)
    fun fin step => ?_
  replace state := state.tick entry slot step
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1856#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1868#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 1872
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q heap regs q9 state later

/-- The program counts the time and calls `FlushStateToDisk`. -/
theorem leads_applyFlush
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 0#64 0#64 us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict)
    (none : f.layer = none) (enough : n + 7 * c ≤ applyRoom c z)
    (next : ∀ q heap us, ApplyRegs K T cell r e b t q → q 9 ≠ 0#64 →
      ApplyState p lib H C K T cell r m V R ts i 0#64 0#64 us f W own (n + 7 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1872#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1754#64, u, mid⟩ post :=
  flush_count entry state later regs u21 (by omega) fun _ _ regs q21 state later =>
    flush_store entry state later regs q21 none (by omega) fun _ _ _ regs good state later =>
      flush_again entry state later regs rfl (by omega) fun q heap regs q9 state later =>
        next q heap _ regs (q9 ▸ good) (by
          rwa [show n + 3 * c + c + 3 * c = n + 7 * c by omega] at state) later

end BtcLean.Impl.ISA.RV64.Chain
