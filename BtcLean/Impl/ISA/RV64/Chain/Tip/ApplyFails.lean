import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck

/-!
  # The failed entry in Core's `ConnectTip` on RV64

  Checked claims:
  * `TipFailed.after`: a failed entry is also a failed entry of a state before steps that keep the
    candidates and the flags.
  * `leads_applyFails`: the program calls `InvalidBlockFound`.
  * `leads_applyMark`: if the verdict is that of an invalid block, the program marks the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e v b t ret code : Word}
  {c k z n : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W X : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {h : TipBlock} {post : State → Prop}

/-- A failed entry is also a failed entry of an earlier state. -/
theorem TipFailed.after (calm : Calm K V W) (failed : TipFailed K W e X) : TipFailed K V e X :=
  ⟨failed.1.trans calm.1, by rw [failed.2.1, calm.2.tips],
    fun a mem other => (failed.2.2.1 a mem other).trans (calm.2.flags a mem), failed.2.2.2⟩

/-- The program calls `InvalidBlockFound`. -/
theorem leads_applyFails
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f V own n mid)
    (u2 : u 2 = r 2 - 1760#64) (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (enough : n + c ≤ applyRoom c z) (bad : code ≠ 5#64) (held : f.held = some h)
    (layer : f.layer = some ⟨v, none⟩) (known : h.entry ∈ K.known) (u10 : u 10 = K.state)
    (u11 : u 11 = h.entry) (u12 : u 12 = T.verdict)
    (next : ∀ q heap us W, q 2 = r 2 - 1760#64 → Keeps saved q u → TipFailed K V h.entry W →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W own (n + c) heap →
        RangesKept H own mid heap → Later p m0 heap → Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨2970852#64, u, mid⟩ post := by
  subst u1
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  have stack : callStack 1044480 u = applyDeep r := apply_stack u2
  have form (us : List (Word × Nat)) :
      (own ++ verdictParts T.verdict us).Perm (own ++ (verdictParts T.verdict us ++ [])) := by
    rw [List.append_nil]
  replace run := run.perm (form us)
  have ready := run.ready stack link (room_less entry.ready.room enough)
  refine leads_handed (entry.calls.fails { ready with later := entry.ready.later.trans ready.later }
      reason bad held layer known u10 u11 u12) run.saved.1.keep
    fun q heap q2 saves _ ⟨i', W, R'', E, step⟩ same => ?_
  obtain ⟨rfl, failed, us', rfl, reason'⟩ := step.out
  obtain ⟨run', _⟩ := run.call step same stack reason'.pairwise
  have settled := run.called step stack
  rw [List.append_nil] at run' settled
  exact next q heap us' W (q2.trans u2) saves (failed.after calm)
    ⟨⟨W, R'', .refl, run'⟩, reason'⟩ (settled.mono fun q mem => .tail _ mem)
      (entry.ready.later.trans (ready.later.trans same))

set_option maxRecDepth 65536 in
/-- The program marks the entry of the block as a failed one. -/
theorem leads_applyMark
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us
      ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ V (applyRest r) n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict)
    (bad : code ≠ 5#64) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q heap us W, ApplyRegs K T cell r e b t q → q 21 = T.verdict → TipFailed K V e W →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us
        ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ W (applyRest r) (n + c) heap →
          Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 420#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 410#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have reason := state.2
  have mode := reason.mode
  have object := reason.object
  rv_run code'
  rv_run code'
  refine leads_applyFails entry (ret := coreRV64ConnectTipBase + 2784#64)
    (h := ⟨e, b, t, 1⟩) state (by rv_fact) (by rv_fact; rfl) (by decide) enough bad rfl rfl
      entry.known (by rv_fact) (by rv_fact) (by rv_fact)
        fun q mid us W q2 saves failed state _ later => ?_
  replace regs : ApplyRegs K T cell r e b t q :=
    regs.kept (by rv_fact) (by rv_keeps)
  have code' := (entry.act.frozen later) .connectTip
  have verdict : q 21 = T.verdict := by rv_fact
  rv_run code' 420
  exact next q mid us W (by apply_regs) (by rv_fact) failed state later

end BtcLean.Impl.ISA.RV64.Chain
