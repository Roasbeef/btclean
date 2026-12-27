import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyOpen

/-!
  # `ConnectTip` with the block of the caller

  Checked claims:
  * `ApplyState.pair`: the program still finds the two pointers of the caller.
  * `leads_applyCached`: if the caller gave a block, the program adds a reference to it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e mode code : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The two pointers of the caller to the block are still in memory. -/
theorem ApplyState.pair
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap) :
    readLE heap (r 13) 8 = x ∧ readLE heap (r 13 + 8#64) 8 = y := by
  have ⟨⟨_, _, _, run⟩, _⟩ := h
  have copy := run.run.moved.copy entry.taken entry.clear
  have first := entry.first
  have second := entry.second
  exact ⟨by rv_fact, by rv_fact⟩

/-- The program goes on with the block in hand after it has asked for the time and the logger. -/
abbrev HeldNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (cell : Word) (c : Nat) (r : Nat → Word) (m : Memory)
    (k z : Nat) (V : ChainView) (R ts : List (Word × Nat)) (e : Word) (post : State → Prop) :
    Prop := ∀ q heap b t n, ApplyRegs K T cell r e b t q → q 21 = T.verdict → b ≠ 0#64 →
      t ≠ 0#64 → q 10 = T.logger → n ≤ units 168 + 7 * c →
        ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
          ⟨V.active, none, some ⟨e, b, t, 1⟩, []⟩ V (applyParts r) n heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 258#64, q, heap⟩ post

set_option maxRecDepth 65536 in
/-- The program adds a reference to the block of the caller. -/
theorem leads_applyCached
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V (applyParts r) c mid) (later : Later p m0 mid)
    (regs : ApplyEarly K T cell r e u) (some : x ≠ 0#64)
    (next : HeldNext p lib H C K T cell c r m k z V R ts e post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 122#64, u, mid⟩ post := by
  have room : applyRoom c z = units 168 + units (48 * (z + 1)) + 40 * c := rfl
  obtain ⟨rfl, rfl, live, rfl⟩ := entry.block.resolve_left fun none => some none.1
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have given := entry.given
  have ⟨u2, u8, u9, u20, u21, u23, u24, u25, kept⟩ := regs
  have ⟨first, second⟩ := state.pair entry
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  rw [ite_eq_right some]
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 138#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  replace regs : ApplyEarly K T cell r T.most q := by apply_early
  have ⟨u2, u8, u9, u20, u21, u23, u24, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 150#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  replace regs : ApplyEarly K T cell r T.most q := by apply_early
  have ⟨u2, u8, u9, u20, u21, u23, u24, u25, kept⟩ := regs
  have ⟨first, second⟩ := state.pair entry
  have code' := (entry.act.frozen later) .connectTip
  have threads := entry.threads.1.shown
  have many : readLE heap 13659328#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  rv_run code' 206
  rv_run code'
  rw [ite_eq_right live]
  rv_run code'
  rw [ite_eq_right many]
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2348#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.joins ready rfl entry.few live (by rv_fact) (by rv_fact))
        fun q heap q2 saves _ state _ _ later => ?_
  have regs : ApplyRegs K T cell r T.most T.block T.control q := by apply_regs
  have q21 : q 21 = T.verdict := by rv_fact
  clear saves u2 u8 u9 u20 u21 u23 u24 u25 kept
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2356#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
      fun q heap q2 saves _ state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  have regs := regs.kept q2 (by rv_keeps)
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2366#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r T.most T.block T.control q := by apply_regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 258
  exact next q heap _ _ _ regs q21 some live q10 (by omega) state

end BtcLean.Impl.ISA.RV64.Chain
