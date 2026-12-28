import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyTip

/-!
  # Core's `ConnectTip` on x86-64 counts the times

  Checked claims:
  * `leads_applyTimes`: the program adds two times to their counters and asks for its chain state.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e b t w mode code : Word} {c k z n : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program adds the times to the counters and asks for the log. -/
private theorem times_count
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2393#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2341#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
    fun q g heap q4 saves forward copy _ state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨hearShown, hear, _, _⟩ := entry.calls.hears run.run.node
  have slot : (1784#64 : Word) ∈ timeSlots := by decide
  have other : (1744#64 : Word) ∈ timeSlots := by decide
  have timer := state.timer entry slot
  have timer' := state.timer entry other
  have ⟨_, part, inside, within⟩ := entry.calls.timers slot run.run.node
  have away : Apart (K.chainman + 1784#64, 8) (applyLow r) :=
    ((run.mine (b := applyLow r) (by simp)).2 part
      (.tail _ (List.mem_append_right _ inside))).mono within
  have ⟨_, part', inside', within'⟩ := entry.calls.timers other run.run.node
  have away' : Apart (K.chainman + 1744#64, 8) (applyLow r) :=
    ((run.mine (b := applyLow r) (by simp)).2 part'
      (.tail _ (List.mem_append_right _ inside'))).mono within'
  x_run code' 2386
  refine leads_pause (known := Changes [(K.chainman + 1784#64, 8)] heap) (by region)
    fun fin step => ?_
  have state := state.tick entry slot step
  replace kept := kept.copied (q := q) (by x_keeps) kept.forward
    (changes_copy step (List.forall_mem_singleton.mpr away))
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code' 2393
  refine leads_pause (known := Changes [(K.chainman + 1744#64, 8)] fin) (by region)
    fun last step => ?_
  have state := state.tick entry other step
  replace kept := kept.copied (q := q) (by x_keeps) kept.forward
    (changes_copy step (List.forall_mem_singleton.mpr away'))
  exact next _ _ last (by x_fact) (kept.copied (by x_keeps) (by have := kept.forward; x_fact)
    fun _ _ => rfl) state

set_option maxRecDepth 65536 in
/-- The program asks twice whether the log is on. -/
private theorem times_quiet
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + 4 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      q 7 = K.chainman →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + 4 * c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2811#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2393#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
    fun q g heap q4 saves forward copy logger state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by x_fact) (by x_fact) (by x_fact))
    fun q g heap q4 saves forward copy off state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  rw [ite_eq_left off]
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
    fun q g heap q4 saves forward copy logger state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by x_fact) (by x_fact) (by x_fact))
    fun q g heap q4 saves forward copy off state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨hearShown, hear, _, _⟩ := entry.calls.hears run.run.node
  x_run code'
  rw [ite_eq_left off]
  rw [show n + c + c + c + c = n + 4 * c by omega] at state
  exact next _ _ heap (by x_fact) (kept.copied (by x_keeps) (by have := kept.forward; x_fact)
    fun _ _ => rfl) (by x_fact) state

set_option maxRecDepth 65536 in
/-- The program asks for the chain state that is active. It is its own one. -/
private theorem times_active
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64) (u7 : u 7 = K.chainman)
    (enough : n + c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2837#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2811#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.actives ready (by x_fact))
    fun q g heap q4 saves forward copy own state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  x_run code'
  exact next _ _ heap (by x_fact) (kept.copied (by x_keeps) (by have := kept.forward; x_fact)
    fun _ _ => rfl) state

/-- The program adds two times to their counters and asks for its chain state. -/
theorem leads_applyTimes
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + 6 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + 6 * c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2837#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2341#64, u, g, mid, fs⟩ post := by
  refine times_count entry state kept u4 (by omega) fun q g heap q4 kept state =>
    times_quiet entry state kept q4 (by omega) fun q g heap q4 kept q7 state =>
      times_active entry state kept q4 q7 (by omega) fun q g heap q4 kept state =>
        next q g heap q4 kept (by
          rwa [show n + c + 4 * c + c = n + 6 * c by omega] at state)

end BtcLean.Impl.ISA.X86.Chain
