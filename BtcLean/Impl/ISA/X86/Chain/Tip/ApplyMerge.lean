import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.TipWithin

/-!
  # Core's `ConnectTip` on x86-64 writes the new coins

  Checked claims:
  * `leads_applyMerge`: the program writes the view into the set of coins and destroys the view.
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
  {fits : List Word → Word → Prop} {lang fs x y d e b t o mode code : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {g : Flags} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The program may use a counter for times. -/
theorem ApplyState.timer
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (slot : o ∈ timeSlots) : Owned (reads p) (writes p) 8 (K.chainman + o, 8) :=
  have ⟨⟨_, _, _, run⟩, _⟩ := h
  (entry.calls.timers slot run.run.node).1

/-- The program stores a new value in a counter for times. -/
theorem ApplyState.tick
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (slot : o ∈ timeSlots) (step : Changes [(K.chainman + o, 8)] mid heap) :
    ApplyState p lib H C K T fs r m V R ts i mode code us f W own n heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := h
  have ⟨own, inside⟩ := entry.calls.timers slot run.run.node
  obtain ⟨run', settled⟩ := run.within step (List.forall_mem_singleton.mpr ⟨own.write, inside⟩)
    (entry.calls.ticks slot run.run.node step)
  exact ⟨⟨V', R', calm, run'⟩, reason.settled (settled.mono fun q mem =>
    .tail _ (List.mem_append_right _ mem))⟩

set_option maxRecDepth 65536 in
/-- The program adds the time to the counter and asks for the log. -/
private theorem merge_count
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W (applyRest r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (u15 : u 15 = (applyView r).1) (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      q 15 = (applyView r).1 → ApplyState p lib H C K T fs r m V R ts i mode code us
        ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W (applyRest r)
          (n + 3 * c) heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 1880#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1792#64, u, g, mid, fs⟩ post := by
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
  have q15 : q 15 = (applyView r).1 := by x_fact
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  x_run code' 1807
  have state := state.store (a := r 4 + 18446744073709550144#64) (v := q 0) (by simp)
    (by region) (by region)
  obtain ⟨timed, at_t⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709550144#64) (q 0) := ⟨_, rfl⟩
  rw [← at_t] at state ⊢
  replace kept : ApplyKept K T r e b t q timed := by
    obtain ⟨u5, u12, u13, u3, df, one, two, three, four⟩ := kept
    exact ⟨u5, u12, u13, u3, df, by rw [at_t]; x_fact, by rw [at_t]; x_fact,
      by rw [at_t]; x_fact, by rw [at_t]; x_fact⟩
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨hearShown, hear, _, _⟩ := entry.calls.hears run.run.node
  have slot : (1760#64 : Word) ∈ timeSlots := by decide
  have timer := state.timer entry slot
  have ⟨_, positive⟩ := entry.calls.counted run.run.node (e := e) rfl
  have ⟨_, part, inside, within⟩ := entry.calls.timers slot run.run.node
  have away : Apart (K.chainman + 1760#64, 8) (applyLow r) :=
    ((run.mine (b := applyLow r) (by simp)).2 part
      (.tail _ (List.mem_append_right _ inside))).mono within
  x_run code' 1835
  refine leads_pause (known := Changes [(K.chainman + 1760#64, 8)] timed) (by region)
    fun fin step => ?_
  have state := state.tick entry slot step
  replace kept := kept.copied (q := q) (by x_keeps) kept.forward
    (changes_copy step (List.forall_mem_singleton.mpr away))
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  rw [ite_eq_right (Int.not_le.mpr positive)]
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
    fun q g heap q4 saves forward copy logger state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  have q15 : q 15 = (applyView r).1 := by x_fact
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
  have q15 : q 15 = (applyView r).1 := by x_fact
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  rw [ite_eq_left off]
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q _ heap (by x_fact) kept q15 state

set_option maxRecDepth 65536 in
/-- The program writes the view into the set of coins and destroys the view. -/
private theorem merge_write
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W (applyRest r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (u15 : u 15 = (applyView r).1) (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us
        ⟨V.active ++ [e], none, applyHeld e b t, []⟩ W (applyParts r) (n + 2 * c) heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 1904#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1880#64, u, g, mid, fs⟩ post := by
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
      entry.calls.merges (v := (applyView r).1) (xs := V.active ++ [e]) ready rfl (by x_fact))
    fun q g heap q4 saves forward copy good state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  have q15 : q 15 = (applyView r).1 := by x_fact
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  rw [ite_eq_right good]
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyCall entry (X := []) (rest := applyRest r) state (.refl _) (by simp)
    (by x_fact) (by have := kept.forward; x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.destroys
      (l := ⟨(applyView r).1, some (V.active ++ [e])⟩) ready rfl (by x_fact))
    (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
    fun f' q g E heap q4 saves forward copy ⟨phase, same, _⟩ state _ => ?_
  subst phase same
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  rw [show n + c + c = n + 2 * c by omega] at state
  exact next q g heap q4 kept state

set_option maxRecDepth 65536 in
/-- The program adds the time to the counter and asks for the log again. -/
private theorem merge_again
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + 3 * c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2150#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1904#64, u, g, mid, fs⟩ post := by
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
  have slot : (1768#64 : Word) ∈ timeSlots := by decide
  have timer := state.timer entry slot
  have ⟨_, part, inside, within⟩ := entry.calls.timers slot run.run.node
  have away : Apart (K.chainman + 1768#64, 8) (applyLow r) :=
    ((run.mine (b := applyLow r) (by simp)).2 part
      (.tail _ (List.mem_append_right _ inside))).mono within
  x_run code' 1943
  refine leads_pause (known := Changes [(K.chainman + 1768#64, 8)] heap) (by region)
    fun fin step => ?_
  have state := state.tick entry slot step
  replace kept := kept.copied (q := q) (by x_keeps) kept.forward
    (changes_copy step (List.forall_mem_singleton.mpr away))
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
  rw [show n + c + c + c = n + 3 * c by omega] at state
  exact next q _ heap (by x_fact) kept state

/-- The program writes the view into the set of coins and destroys the view. -/
theorem leads_applyMerge
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ W (applyRest r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (u15 : u 15 = (applyView r).1) (enough : n + 8 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us
        ⟨V.active ++ [e], none, applyHeld e b t, []⟩ W (applyParts r) (n + 8 * c) heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 2150#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1792#64, u, g, mid, fs⟩ post := by
  refine merge_count entry state kept u4 u15 (by omega) fun q g heap q4 kept q15 state =>
    merge_write entry state kept q4 q15 (by omega) fun q g heap q4 kept state =>
      merge_again entry state kept q4 (by omega) fun q g heap q4 kept state =>
        next q g heap q4 kept (by
          rwa [show n + 3 * c + 2 * c + 3 * c = n + 8 * c by omega] at state)

end BtcLean.Impl.ISA.X86.Chain
