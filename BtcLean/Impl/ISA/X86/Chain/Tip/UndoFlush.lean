import BtcLean.Impl.ISA.X86.Chain.Tip.UndoCheck

/-!
  # `DisconnectTip` on x86-64 writes the new coins

  Checked claims:
  * `leads_undoFlush`: the program writes the view into the set of coins, destroys the view and
    writes the state to the disk.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e s ret : Word} {c most n : Nat} {m0 m mid : Memory}
  {r u : Nat → Word} {g : Flags} {i : Stage} {V : ChainView} {R ts us own : List (Word × Nat)}
  {xs : List Word} {f : TipPhase} {post : State → Prop}

/-- The program calls `FlushStateToDisk` with the verdict of its caller. -/
private theorem flush_call (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f V own n mid)
    (kept : UndoKept K r e s T.pool T.verdict u mid) (low : undoLow r ∈ own)
    (u4 : u 4 = r 4 - 768#64) (back : readLE mid (r 4 - 768#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ undoRoom c most) (none : f.layer = none) (u7 : u 7 = K.state)
    (u6 : u 6 = T.verdict) (u2 : u 2 = 1#64) (u1 : u 1 = 0#64)
    (next : ∀ q g' heap us, q 4 = r 4 - 760#64 → UndoKept K r e s T.pool T.verdict q heap →
      (q 0).setWidth 8 ≠ 0#8 → q 13 = u 13 →
      UndoState p lib H C K T fs r m i V R ts us f V own (n + c) heap →
        Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨4212336#64, u, g, mid, fs⟩ post := by
  obtain ⟨tip, reason⟩ := state
  have form (us : List (Word × Nat)) : own ++ verdictParts T.verdict us =
      own ++ (verdictParts T.verdict us ++ []) := by rw [List.append_nil]
  rw [form] at tip
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ⟨top, deep⟩ := undo_callee entry u4
  refine leads_tipCall tip entry.ready.later (undo_stack u4) (at_ ▸ link) top kept.forward
    deep entry.ready.room enough
    (fun _ _ _ ready => entry.calls.stores ready none u7 u6 u2 u1 reason)
    (fun _ _ _ _ ⟨_, _, us, same, reason⟩ => same ▸ reason.pairwise)
    fun f' q g' E heap q4 saves df state ⟨phase, good, us, same, reason⟩ settled _ => ?_
  subst phase same
  rw [← form] at state
  have used : Settled H own mid heap := settled.mono fun q mem => by
    simp only [List.mem_cons, List.mem_append]
    tauto
  have q4' : q 4 = r 4 - 760#64 := by
    rw [q4, u4]
    bv_decide
  rw [at_]
  exact next q g' heap us q4' (kept.copied saves df (used.copies _ low)) good (by x_fact)
    ⟨state, reason⟩

set_option maxRecDepth 65536 in
/-- The program writes the view into the set of coins, destroys it, notes the height of the new tip
for the prune locks, and calls `FlushStateToDisk`. -/
theorem leads_undoFlush (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts ts
      ⟨V.active, undoLayer r (xs ++ [d]), undoHeld e s 1, []⟩ V (undoRest r) n mid)
    (kept : UndoKept K r e s T.pool T.verdict u mid) (u4 : u 4 = r 4 - 760#64)
    (u13 : u 13 = (undoView r).1) (enough : n + (c + c + c + c + c) ≤ undoRoom c most)
    (next : ∀ q g heap us, q 4 = r 4 - 760#64 → q 13 = K.state → (q 14).setWidth 8 ≠ 0#8 →
      UndoKept K r e s T.pool T.verdict q heap →
      UndoState p lib H C K T fs r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ V
        (undoParts r) (n + c + c + c + c + c) heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 1064#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 778#64, u, g, mid, fs⟩ post := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoBare entry state kept (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.merges ready rfl (by x_fact)) fun q g heap q4 kept more state good _ => ?_
  have q13 : q 13 = (undoView r).1 := more.1.trans (by x_fact)
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  rw [ite_eq_right good]
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoCall entry
    (as := [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r]) (X := [])
    (bs := [(r 4 - 656#64, 8), (r 4 - 584#64, 64), (r 4 - 1048568#64, 3328)])
    state kept (by simp) (by x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.destroys (l := ⟨(undoView r).1, some (xs ++ [d])⟩) ready rfl
      (by x_fact)) (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
    fun f' q g E heap q4 kept _ state ⟨phase, same, _⟩ _ => ?_
  subst phase same
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoBare entry state kept (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
    fun q g heap q4 kept _ state logger _ => ?_
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoBare entry state kept (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by x_fact) (by x_fact) (by x_fact))
    fun q g heap q4 kept _ state off _ => ?_
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  have tipReg := kept.tip
  have one := kept.state
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have ⟨fields, manager⟩ := entry.calls.files node
  have ⟨lockShown, lock⟩ := entry.calls.locks node
  have shown : Shown (reads p) 8 (e, 152) := (node.chain.entries e entry.tip).shown
  x_run code'
  rw [ite_eq_left off]
  x_run code' 872
  refine leads_pause (known := fun fin => Changes [(r 4 - 708#64, 4)] heap fin)
    (by region) fun fin step => ?_
  have state := UndoState.stored (as := undoParts r) (bs := [])
    (show UndoState p lib H C K T fs r m i V R ts ts
      ⟨xs ++ [d], none, undoHeld e s 1, []⟩ V (undoParts r ++ [])
        (n + c + c + c + c) heap by rw [List.append_nil]; exact state) step
    (List.forall_mem_singleton.mpr
      ⟨show RV64.Span (writes p) (r 4 - 708#64) 4 by region, undoLow r, by simp, by region⟩)
  rw [List.append_nil] at state
  have slots : Copy heap fin (r 4 - 760#64) (r 4 - 760#64) 52 := changes_copy step
    (List.forall_mem_singleton.mpr
      (show Apart (r 4 - 708#64, 4) (r 4 - 760#64, 52) by region))
  replace kept : UndoKept K r e s T.pool T.verdict q fin :=
    ⟨kept.frame, kept.tip, kept.block, kept.other, kept.forward,
      (by have := kept.state; x_fact), (by have := kept.body; x_fact),
      (by have := kept.slot; x_fact)⟩
  clear slots step
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨_, lock⟩ := entry.calls.locks run.run.node
  have code' := (entry.act.frozen (state.base entry.ready.later).2) .disconnectTip
  have one : readLE fin (r 4 - 720#64) 8 = K.state := by have := kept.state; x_fact
  have two : readLE fin (r 4 - 736#64) 8 = T.verdict := by have := kept.slot; x_fact
  have frame := kept.frame
  x_run code' 886
  refine leads_pause (known := fun last => Changes [(r 4 - 744#64, 8)] fin last)
    (by region) fun last step => ?_
  have state := UndoState.stored (as := undoParts r) (bs := [])
    (show UndoState p lib H C K T fs r m i V R ts ts
      ⟨xs ++ [d], none, undoHeld e s 1, []⟩ V (undoParts r ++ [])
        (n + c + c + c + c) fin by rw [List.append_nil]; exact state) step
    (List.forall_mem_singleton.mpr
      ⟨show RV64.Span (writes p) (r 4 - 744#64) 8 by region, undoLow r, by simp, by region⟩)
  replace kept : UndoKept K r e s T.pool T.verdict q last := by
    have slots : Copy fin last (r 4 - 736#64) (r 4 - 736#64) 40 := changes_copy step
      (List.forall_mem_singleton.mpr
        (show Apart (r 4 - 744#64, 8) (r 4 - 736#64, 40) by region))
    exact ⟨kept.frame, kept.tip, kept.block, kept.other, kept.forward,
      (by have := kept.state; x_fact), (by have := kept.body; x_fact),
      (by have := kept.slot; x_fact)⟩
  have code' := (entry.act.frozen (state.base entry.ready.later).2) .disconnectTip
  have one' : readLE last (r 4 - 720#64) 8 = K.state := kept.state
  have two' : readLE last (r 4 - 736#64) 8 = T.verdict := kept.slot
  have frame := kept.frame
  x_run code'
  x_run code'
  refine leads_undoPush entry state kept ?_ rfl fun heap' state kept back _ => ?_
  · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  refine flush_call entry state kept (by simp) (by x_fact) back (by unfold Canonical; decide)
    (by omega) rfl (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    fun q g heap'' us q4 kept good reg state => ?_
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  x_run code'
  rw [ite_eq_right good]
  have low : (BitVec.setWidth 64 (BitVec.setWidth 32 (q 0))).setWidth 8 = (q 0).setWidth 8 := by
    bv_decide
  refine next _ _ heap'' us (by x_fact) (by x_fact) ?_ (kept.moved (by x_keeps)) state
  change (BitVec.setWidth 64 (BitVec.setWidth 32 (q 0))).setWidth 8 ≠ 0#8
  rw [low]
  exact good

end BtcLean.Impl.ISA.X86.Chain
