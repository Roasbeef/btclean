import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCount
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyEarly
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyKept

/-!
  # Core's `ConnectTip` on x86-64 takes the block of the caller

  Checked claims:
  * `ApplyState.pair`: the program still finds the two pointers of the caller.
  * `leads_applyCached`: if the caller gave a block, the program adds a reference to it.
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
  {fits : List Word → Word → Prop} {lang fs x y d e mode code : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {g : Flags} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The two pointers of the caller to the block are still in memory. -/
theorem ApplyState.pair
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n heap) :
    readLE heap (r 1) 8 = x ∧ readLE heap (r 1 + 8#64) 8 = y := by
  have ⟨⟨_, _, _, run⟩, _⟩ := h
  have copy := run.run.moved.copy entry.taken entry.clear
  have first := entry.first
  have second := entry.second
  exact ⟨by x_fact, by x_fact⟩

/-- The program goes on with the block in hand after it has asked for the time and the logger. -/
abbrev HeldNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fs : Word) (c : Nat) (r : Nat → Word) (m : Memory)
    (k z : Nat) (V : ChainView) (R ts : List (Word × Nat)) (e : Word) (post : State → Prop) :
    Prop := ∀ q g heap b t n, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap → b ≠ 0#64 →
      t ≠ 0#64 → n ≤ units 128 + 7 * c →
        ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
          ⟨V.active, none, some ⟨e, b, t, 1⟩, []⟩ V (applyParts r) n heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 401#64, q, g, heap, fs⟩ post

set_option maxRecDepth 65536 in
/-- The program adds a reference to the block of the caller. -/
theorem leads_applyCached
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V (applyParts r) c mid)
    (kept : ApplyEarly K T r e u mid) (u4 : u 4 = r 4 - 1480#64) (some : x ≠ 0#64)
    (next : HeldNext p lib H C K T fs c r m k z V R ts e post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 105#64, u, g, mid, fs⟩ post := by
  have room : applyRoom c z = units 128 + units (48 * (z + 1)) + 40 * c := rfl
  obtain ⟨rfl, rfl, live, rfl⟩ := entry.block.resolve_left fun none => some none.1
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have given := entry.given
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have ⟨first, second⟩ := state.pair entry
  have caller := kept.caller
  have frame := kept.frame
  x_run code'
  rw [ite_eq_right some]
  x_run code'
  have ⟨frame', entry', verdict', caller', forward', one, two, three⟩ := kept
  clear kept
  have state := state.store (a := r 4 + 18446744073709550176#64) (v := u 0) (by simp)
    (by region) (by region)
  obtain ⟨timed, at_⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709550176#64) (u 0) := ⟨_, rfl⟩
  rw [← at_] at state ⊢
  have one : readLE timed (r 4 - 1424#64) 8 = K.state := by rw [at_]; x_fact
  have two : readLE timed (r 4 - 1456#64) 8 = T.trace := by rw [at_]; x_fact
  have three : readLE timed (r 4 - 1464#64) 8 = T.pool := by rw [at_]; x_fact
  have kept : ApplyEarly K T r T.most u timed :=
    ⟨frame', entry', verdict', caller', forward', one, two, three⟩
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) kept.forward back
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
  refine leads_applyBare entry state (by simp) (by x_fact) kept.forward back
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
  have ⟨first, second⟩ := state.pair entry
  have ⟨count, _⟩ := state.joined entry rfl entry.few live
  have threads : RV64.Span (reads p) 16514432#64 8 := entry.threads.1.shown.read
  have caller := kept.caller
  x_run code'
  rw [ite_eq_right live]
  x_run code'
  have state := state.store (a := r 4 + 18446744073709550184#64) (v := T.block) (by simp)
    (by region) (by region)
  obtain ⟨held, at_⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709550184#64) T.block := ⟨_, rfl⟩
  rw [← at_] at state ⊢
  have ⟨_, later⟩ := state.base entry.ready.later
  have many : readLE held 16514432#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  rw [ite_eq_right many]
  have code' := (entry.act.frozen later) .connectTip
  have ⟨count, join⟩ := state.joined entry rfl entry.few live
  x_run code'
  obtain ⟨counted, at_'⟩ : ∃ x, x = Btcd.RiscV.storeLE 4 held (T.control + 8#64)
      (BitVec.setWidth 64 (BitVec.setWidth 32 (readLE held (T.control + 8#64) 4) + 1#32)) :=
    ⟨_, rfl⟩
  rw [← at_']
  have ⟨state, used, _⟩ := join counted
    (by rw [at_']; exact changes_store (fun _ _ => rfl) .refl (.head _) _)
    (by
      rw [at_']
      x_fact
      bv_decide)
  have slots := used.copies (applyLow r) (by simp)
  have ⟨frame', entry', verdict', caller', forward', one, two, three⟩ := kept
  have new : ApplyKept K T r T.most T.block T.control
      (put (put (put q 4 (r 4 + 18446744073709550128#64)) 3 T.control) 0 T.block) held :=
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by rw [at_]; x_fact,
      by rw [at_]; x_fact, by rw [at_]; x_fact, by rw [at_]; x_fact⟩
  replace new := new.copied (fun _ _ => rfl) new.forward slots
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) new.forward back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
    fun q g heap q4 saves forward copy _ state _ => ?_
  replace new := new.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := new.frame
  x_run code'
  have state := state.store (a := r 4 + 18446744073709550168#64) (v := q 0) (by simp)
    (by region) (by region)
  obtain ⟨timed, at_t⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709550168#64) (q 0) := ⟨_, rfl⟩
  rw [← at_t] at state ⊢
  have ⟨u5, u12, u13, u3, df, one, two, three, four⟩ := new
  have new : ApplyKept K T r T.most T.block T.control q timed :=
    ⟨u5, u12, u13, u3, df, by rw [at_t]; x_fact, by rw [at_t]; x_fact, by rw [at_t]; x_fact,
      by rw [at_t]; x_fact⟩
  clear one two three four
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) new.forward back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
    fun q g heap q4 saves forward copy logger state _ => ?_
  replace new := new.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := new.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) new.forward back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by x_fact) (by x_fact) (by x_fact))
    fun q g heap q4 saves forward copy off state _ => ?_
  replace new := new.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := new.frame
  x_run code'
  rw [ite_eq_left off]
  exact next q _ heap T.block T.control _ (by x_fact) new some live (by omega) state

end BtcLean.Impl.ISA.X86.Chain
