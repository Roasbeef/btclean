import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoShell

/-!
  # The write to the disk in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoFlush`: the program writes no log and finds no prune lock, and it calls
    `FlushStateToDisk`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s g ret : Word} {c most n : Nat} {m0 m mid heap : Memory}
  {r u : Nat → Word} {i : Stage} {V : ChainView} {R ts us own : List (Word × Nat)}
  {xs : List Word} {f : TipPhase} {post : State → Prop}

/-- The parts of the frame after the end of the coin view. -/
abbrev undoBack (r : Nat → Word) : List (Word × Nat) := undoView r :: undoRest r

/-- The program calls `FlushStateToDisk` with the verdict of its caller. -/
private theorem flush_call (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V own n mid)
    (regs : UndoRegs K T.pool cell r e s g u) (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (enough : n + c ≤ undoRoom c most) (none : f.layer = none) (u10 : u 10 = K.state)
    (u11 : u 11 = T.verdict) (u12 : u 12 = 1#64) (u13 : u 13 = 0#64)
    (next : ∀ q heap us, UndoRegs K T.pool cell r e s g q → q 10 ≠ 0#64 →
      UndoState p lib H C K T cell r m i V R ts us f V own (n + c) heap →
        Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨2974060#64, u, mid⟩ post := by
  subst u1
  obtain ⟨tip, reason⟩ := state
  have form (us : List (Word × Nat)) : own ++ verdictParts T.verdict us =
      own ++ (verdictParts T.verdict us ++ []) := by rw [List.append_nil]
  rw [form] at tip
  refine leads_tipCall tip entry.ready.later (undo_stack regs.1) link entry.ready.room enough
    (fun _ _ _ ready => entry.calls.stores ready none u10 u11 u12 u13 reason)
      (fun _ _ _ _ ⟨_, _, us, same, reason⟩ => same ▸ reason.pairwise)
        fun f' q E heap q2 saves state ⟨phase, good, us, same, reason⟩ _ _ => ?_
  subst phase same
  rw [← form] at state
  exact next q heap us (regs.kept q2 saves) good ⟨state, reason⟩

set_option maxRecDepth 65536 in
/-- The program asks for the logger, notes the height of the new tip for the prune locks, and calls
`FlushStateToDisk`. -/
theorem leads_undoFlush (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V (undoBack r) n mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u) (enough : n + (c + c + c) ≤ undoRoom c most)
    (none : f.layer = none)
    (next : ∀ q heap g us, UndoRegs K T.pool cell r e s g q → g ≠ 0#64 →
      UndoState p lib H C K T cell r m i V R ts us f V (undoBack r) (n + c + c + c) heap →
        Leads p lib ⟨coreRV64DisconnectTipBase + 1030#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 844#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoBare (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 852#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.log ready) fun q heap regs _ state q10 _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoBare (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 864#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap regs _ state q10 _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have fields := node.chain.fields
  have manager := node.chain.manager
  have at_ := node.chain.entries e entry.tip
  have shown := at_.shown
  have height := at_.height
  have ⟨lockShown, lock⟩ := entry.calls.locks node
  rv_run code' 868
  rv_run code' 1012
  rv_run code'
  have low : Span p.writable (r 2 - 868#64) 4 := by region
  refine leads_pause (known := Changes [(r 2 - 868#64, 4)] heap) (by region) fun fin step => ?_
  have state := state.stored (as := [undoView r, undoLow r]) step
    (List.forall_mem_singleton.mpr ⟨low, undoLow r, by simp, by region⟩)
  refine flush_call (s := s) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 1024#64) entry state
    (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) none (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) fun q heap us regs good state => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code' 1030
  rw [ite_eq_right good]
  exact next _ heap (q 10) us (by undo_regs) good state

end BtcLean.Impl.ISA.RV64.Chain
