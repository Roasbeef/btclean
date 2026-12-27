import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipWithin
import BtcLean.Impl.ISA.SameStore

/-!
  # The coins of the new block in Core's `ConnectTip` on RV64

  Checked claims:
  * `ApplyState.tick`: the state after the program has changed a counter for times.
  * `leads_applyMerge`: the program writes the coin view into the set of coins and removes the coins
    from the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List HeldBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t o mode code : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The program may use a counter for times. -/
theorem ApplyState.timer
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (slot : o ∈ timeSlots) : Owned p.readable p.writable 8 (K.chainman + o, 8) :=
  have ⟨⟨_, _, _, run⟩, _⟩ := h
  (entry.calls.timers slot run.run.node).1

/-- The program stores a new value in a counter for times. -/
theorem ApplyState.tick
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (slot : o ∈ timeSlots) (step : Changes [(K.chainman + o, 8)] mid heap) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := h
  have ⟨own, inside⟩ := entry.calls.timers slot run.run.node
  obtain ⟨run', settled⟩ := run.within step (List.forall_mem_singleton.mpr ⟨own.write, inside⟩)
    (entry.calls.ticks slot run.run.node step)
  exact ⟨⟨V', R', calm, run'⟩, reason.settled (settled.mono fun q mem =>
    .tail _ (List.mem_append_right _ mem))⟩

set_option maxRecDepth 65536 in
/-- The program adds the time to the counter and asks for the log. -/
private theorem merge_count
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u19 : u 19 = (applyView r).1)
    (u21 : u 21 = T.verdict) (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 19 = (applyView r).1 → q 21 = T.verdict →
      ApplyState p lib H C K T cell r m V R ts i mode code us
        ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W own (n + 3 * c)
          heap → Later p m0 heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 1624#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1566#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1574#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
      fun q heap q2 saves _ state _ _ later => ?_
  have q19 : q 19 = (applyView r).1 := by rv_fact
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have chainman := node.chain.chainman
  have fields := node.chain.fields
  have slot : (1760#64 : Word) ∈ timeSlots := by decide
  have timer := state.timer entry slot
  have ⟨shown, positive⟩ := entry.calls.counted node (e := e) rfl
  rv_run code'
  rw [ite_eq_right (Int.not_le.mpr positive)]
  refine leads_pause (known := Changes [(K.chainman + 1760#64, 8)] heap) (by region)
    fun fin step => ?_
  replace state := state.tick entry slot step
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1608#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  have q19 : q 19 = (applyView r).1 := by rv_fact
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1620#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  have q19 : q 19 = (applyView r).1 := by rv_fact
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 1624
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q heap regs q19 q21 state later

set_option maxRecDepth 65536 in
/-- The program writes the view into the set of coins and removes the coins from the view. -/
theorem leads_applyMerge
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W (applyRest r) n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u19 : u 19 = (applyView r).1)
    (u21 : u 21 = T.verdict) (enough : n + 5 * c ≤ applyRoom c z)
    (next : ∀ q heap cs, ApplyRegs K T cell r e b t q → q 21 = T.verdict →
      ViewShell p H (applyView r).1 cs heap →
        ApplyState p lib H C K T cell r m V R ts i mode code us
          ⟨V.active ++ [e], none, applyHeld e b t, []⟩ W
            ((applyView r :: chunkParts cs) ++ applyRest r) (n + 5 * c) heap → Later p m0 heap →
              Leads p lib ⟨coreRV64ConnectTipBase + 1660#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1566#64, u, mid⟩ post := by
  refine merge_count entry state later regs u19 u21 (by omega) fun u mid regs u19 u21 state later =>
    ?_
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1634#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.merges ready rfl (by rv_fact)) fun q heap q2 saves good state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have face : readLE heap (r 2 - 576#64) 8 = 13519552#64 :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    entry.calls.face (l := ⟨r 2 - 576#64, some (V.active ++ [e])⟩) run.run.node rfl
  have table := entry.table.1.shown
  have word := (entry.table.1.first later 8 (Nat.le_refl 8)).trans entry.table.2
  rv_run code'
  rw [ite_eq_right good]
  rv_run code'
  rw [store_same (by rv_fact)]
  refine leads_applyCall entry (ret := coreRV64ConnectTipBase + 1660#64) (X := [])
    (rest := applyRest r) state (.refl _) (by rv_fact) (by rv_fact; rfl) (by decide) (by omega)
      (fun _ _ _ ready => entry.calls.empties (l := ⟨r 2 - 576#64, some (V.active ++ [e])⟩) ready
        rfl (by rv_fact)) (fun _ _ _ _ ⟨_, cs, same, shell⟩ => same ▸ shell.apart)
          fun f' q E out q2 saves ⟨phase, cs, same, shell⟩ state _ _ later => ?_
  subst phase same
  rw [show n + 3 * c + c + c = n + 5 * c by omega] at state
  exact next q out cs (by apply_regs) (by rv_fact) shell state later

end BtcLean.Impl.ISA.RV64.Chain
