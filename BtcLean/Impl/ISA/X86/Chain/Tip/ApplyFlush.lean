import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyMerge

/-!
  # Core's `ConnectTip` on x86-64 writes the state to the disk

  Checked claims:
  * `leads_applyFlush`: the program calls `FlushStateToDisk`, which succeeds.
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
  {fits : List Word → Word → Prop} {lang fs x y d e b t w : Word} {c k z n : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The frame after `FlushStateToDisk`. The register of the verdict now holds the result `w`. -/
abbrev ApplyStored (K : ChainPlace) (T : TipPlace) (r : Nat → Word) (e b t w : Word)
    (u : Nat → Word) (heap : Memory) : Prop :=
  ApplyKept K { T with verdict := w } r e b t u heap

set_option maxRecDepth 65536 in
/-- The program calls `FlushStateToDisk`. -/
private theorem flush_store
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 0#64 0#64 us f W (applyParts r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (none : f.layer = none) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q g heap us w, q 4 = r 4 - 1480#64 → w.setWidth 8 ≠ 0#8 →
      ApplyStored K T r e b t w q heap →
        ApplyState p lib H C K T fs r m V R ts i 0#64 0#64 us f W (applyParts r) (n + c) heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 2183#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2150#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  have verdict := kept.verdict
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyJudge entry (X := [])
    (found := fun f' q E mode code _ =>
      E = [] ∧ f' = f ∧ (q 0).setWidth 8 ≠ 0#8 ∧ mode = 0#64 ∧ code = 0#64)
    state (.refl _) (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) enough
    (fun _ _ _ ready reason => entry.calls.stores ready none (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) reason) ?_ ?_
  · rintro f' q F heap ⟨phase, good, us, rfl, reason⟩
    exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl, phase, good, rfl, rfl⟩
  · rintro f' q g E us mode code heap q4 saves forward copy ⟨rfl, rfl, good, rfl, rfl⟩ state _
    replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
      (pushed i lt)
    clear copy pushed saves chainstate verdict frame
    have ⟨_, later⟩ := state.base entry.ready.later
    have code' := (entry.act.frozen later) .connectTip
    have frame := kept.frame
    x_run code'
    rw [ite_eq_right good]
    obtain ⟨u5, u12, _, u3, df, one, two, three, four⟩ := kept
    refine next _ _ heap us (BitVec.setWidth 64 (BitVec.setWidth 32 (q 0))) (by x_fact) ?_
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact⟩ state
    simpa [BitVec.setWidth_setWidth_of_le] using good

set_option maxRecDepth 65536 in
/-- The program adds the time to the counter and asks for the log. -/
private theorem flush_again
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + 3 * c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2249#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2183#64, u, g, mid, fs⟩ post := by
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
  have slot : (1776#64 : Word) ∈ timeSlots := by decide
  have timer := state.timer entry slot
  have ⟨_, part, inside, within⟩ := entry.calls.timers slot run.run.node
  have away : Apart (K.chainman + 1776#64, 8) (applyLow r) :=
    ((run.mine (b := applyLow r) (by simp)).2 part
      (.tail _ (List.mem_append_right _ inside))).mono within
  x_run code' 2218
  refine leads_pause (known := Changes [(K.chainman + 1776#64, 8)] heap) (by region)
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

/-- The program calls `FlushStateToDisk`, which succeeds. -/
theorem leads_applyFlush
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 0#64 0#64 us f W (applyParts r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (none : f.layer = none) (enough : n + 4 * c ≤ applyRoom c z)
    (next : ∀ q g heap us w, q 4 = r 4 - 1480#64 → w.setWidth 8 ≠ 0#8 →
      ApplyStored K T r e b t w q heap →
        ApplyState p lib H C K T fs r m V R ts i 0#64 0#64 us f W (applyParts r) (n + 4 * c)
          heap → Leads p lib ⟨coreAMD64ConnectTipBase + 2249#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2150#64, u, g, mid, fs⟩ post := by
  refine flush_store entry state kept u4 none (by omega) fun q g heap us w q4 good kept state =>
    flush_again entry state kept q4 (by omega) fun q g heap q4 kept state =>
      next q g heap us w q4 good kept (by
        rwa [show n + c + 3 * c = n + 4 * c by omega] at state)

end BtcLean.Impl.ISA.X86.Chain
