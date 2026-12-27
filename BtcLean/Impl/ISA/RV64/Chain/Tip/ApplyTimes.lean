import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyMerge

/-!
  # The times of a new block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyTimes`: the program counts the time of the last part and of the whole block, and
    asks for the active `Chainstate`.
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
/-- The program adds the times to two counters and asks for the log. -/
private theorem times_count
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 9 = g →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + 3 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 2098#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1916#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1924#64) state (by rv_fact)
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
  have slot : 1784#64 ∈ timeSlots := by decide
  have whole : 1744#64 ∈ timeSlots := by decide
  have timer := state.timer entry slot
  have timer' := state.timer entry whole
  rv_run code' 1950
  refine leads_pause (known := Changes [(K.chainman + 1784#64, 8)] heap) (by region)
    fun fin step => ?_
  replace state := state.tick entry slot step
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 1954
  refine leads_pause (known := Changes [(K.chainman + 1744#64, 8)] fin) (by region)
    fun heap step => ?_
  replace state := state.tick entry whole step
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1962#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1974#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 2098
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q heap regs q9 state later

set_option maxRecDepth 65536 in
/-- The program asks for the log and for the active `Chainstate`. -/
private theorem times_active
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 9 = g →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + 3 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 2260#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 2098#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2106#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2118#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have chainman := node.chain.chainman
  have fields := node.chain.fields
  rv_run code' 2244
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2250#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.actives ready (by rv_fact)) fun q heap q2 saves q10 state _ _ later => ?_
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 2260
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q heap regs q9 state later

/-- The program counts the times and asks for the active `Chainstate`, which is this one. -/
theorem leads_applyTimes
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (enough : n + 6 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 9 = g →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + 6 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 2260#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1916#64, u, mid⟩ post :=
  times_count entry state later regs u9 (by omega) fun _ _ regs q9 state later =>
    times_active entry state later regs q9 (by omega) fun q heap regs q9 state later =>
      next q heap regs q9 (by rwa [show n + 3 * c + 3 * c = n + 6 * c by omega] at state) later

end BtcLean.Impl.ISA.RV64.Chain
