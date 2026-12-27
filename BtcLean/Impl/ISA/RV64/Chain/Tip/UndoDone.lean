import BtcLean.Impl.ISA.RV64.Chain.Tip.TipEnd
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoTip

/-!
  # The end of Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoTell`: the program tells other parts of the program about the block.
  * `leads_undoDone`: the program gives the block back, restores the registers and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s g w ret : Word} {c most n : Nat} {m0 m mid : Memory}
  {r u : Nat → Word} {i : Stage} {V W : ChainView} {R ts us own : List (Word × Nat)}
  {xs : List Word} {post : State → Prop}

/-- `DisconnectTip` returned true. The active chain is `ys`, and the verdict of the caller is still
the verdict on a valid block. -/
def Undone (p : Permissions) (H : Heap (Data p)) (K : ChainPlace) (verdict : Word) (i : Stage)
    (V : ChainView) (ys : List Word) : NodeClaim := fun q i' V' _ E' heap =>
  q 10 ≠ 0#64 ∧ i' = i ∧ V'.active = ys ∧ Alike K V V' ∧ ∃ ts, E' = verdictParts verdict ts ∧
    VerdictAt p H verdict 0#64 0#64 ts heap

set_option maxRecDepth 65536 in
/-- The program adds a reference to the block, calls `BlockDisconnected` with a pointer to the block,
and gives this reference back. -/
theorem leads_undoTell (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ W
      (undoBack r) n mid)
    (regs : UndoRegs K w cell r e s g u) (enough : n + c + c + c ≤ undoRoom c most)
    (live : s ≠ 0#64)
    (next : ∀ q heap, UndoRegs K w cell r e s g q →
      UndoState p lib H C K T cell r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ W
        (undoBack r) (n + c + c + c) heap →
          Leads p lib ⟨coreRV64DisconnectTipBase + 590#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 1114#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have ⟨hearShown, hear⟩ := entry.calls.hears node
  have chainman := node.chain.chainman
  have fields := node.chain.fields
  have signals := entry.signals
  have threads := entry.threads.1.shown
  have pair : Span p.writable (r 2 - 744#64) 16 := by region
  rv_run code'
  rw [ite_eq_right signals]
  rv_run code' 1130
  refine leads_pause (known := fun fin => Changes [undoPair r] mid fin ∧
    readLE fin (r 2 - 744#64) 8 = s + 56#64 ∧ readLE fin (r 2 - 736#64) 8 = s)
      ⟨by region, by rv_fact, by rv_fact⟩ fun fin ⟨step, first, second⟩ => ?_
  have state := state.stored (as := [undoView r, undoLow r, undoPair r]) step
    (List.forall_mem_singleton.mpr ⟨pair, undoPair r, by simp, .refl⟩)
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have many : readLE fin 13659328#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  rv_run code'
  rw [ite_eq_right many]
  rv_run code'
  refine leads_undoBare (s := s) (w := w) (g := g) (ret := coreRV64DisconnectTipBase + 1600#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.shares ready rfl (Nat.one_lt_two_pow (by decide)) (by rv_fact) (by rv_fact))
        fun q heap regs ⟨m9, _⟩ state _ settled => ?_
  have copy : Copy fin heap (r 2 - 744#64) (r 2 - 744#64) 16 :=
    settled.copies (undoPair r) (by simp)
  have one : readLE heap (r 2 - 744#64) 8 = s + 56#64 := by rv_fact
  have two : readLE heap (r 2 - 744#64 + 8#64) 8 = s := by rv_fact
  clear copy
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  replace state : UndoState p lib H C K T cell r m i V R ts us
      ⟨xs ++ [d], none, undoHeld e s 2, []⟩ W (undoBack r) (n + c) heap := state
  have own : Owned p.readable p.writable 8 (undoPair r) := by region
  rv_run code' 1148
  rv_run code'
  refine leads_undoCall (s := s) (w := w) (g := g) (ret := coreRV64DisconnectTipBase + 1158#64)
    entry (as := [undoView r, undoLow r]) (X := [undoPair r])
      (bs := [undoVector r, undoBest r, undoHash r, (r 2 - 640#64, 64), (r 2 - 1048576#64, 3184)])
        state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
          entry.calls.announces ready rfl signals own one two (by rv_fact) (by rv_fact)
            (by rv_fact)) (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
              fun f' q E heap regs _ state ⟨phase, same, _, back⟩ _ => ?_
  subst phase same
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have back : readLE heap (r 2 - 736#64) 8 = s := by rv_fact
  rv_run code'
  rw [ite_eq_right live]
  rv_run code'
  refine leads_undoBare (s := s) (w := w) (g := g) (ret := coreRV64DisconnectTipBase + 1172#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.drops ready rfl Nat.two_pos (by rv_fact)) fun q heap regs _ state _ _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code' 590
  exact next _ heap (by undo_regs) state

/-- The order of the parts of the frame. -/
private theorem undo_order : (undoBack r).Perm (undoParts r) :=
  (List.perm_middle (a := undoView r) (l₁ := [undoLow r, undoPair r, undoVector r, undoBest r,
    undoHash r]) (l₂ := [(r 2 - 640#64, 64), (r 2 - 1048576#64, 3184)])).symm

set_option maxRecDepth 65536 in
/-- The program gives the block back, restores the registers and returns. -/
theorem leads_undoDone (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ W
      (undoBack r) n mid)
    (regs : UndoRegs K w cell r e s g u) (enough : n + c ≤ undoRoom c most) (good : g ≠ 0#64)
    (active : W.active = xs ++ [d]) (alike : Alike K V W) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 590#64, u, mid⟩
      (Handed H ⟨coreRV64DisconnectTipBase, r, m⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep p H C.idle K (undoRoom c most) 1048576 V R
            (verdictParts T.verdict ts) r m (Undone p H K T.verdict i V (xs ++ [d])) q heap
              i' V' R' E') := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoBare (s := s) (w := w) (g := g) (ret := coreRV64DisconnectTipBase + 600#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) enough (fun _ _ _ ready =>
      entry.calls.drops ready rfl Nat.one_pos (by rv_fact)) fun q heap regs _ state _ _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨saved, later⟩ := state.base entry.ready.later
  obtain ⟨host, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := (entry.act.frozen later) .disconnectTip
  have link := entry.ready.link
  obtain ⟨tip, reason⟩ := state
  have phase : (⟨xs ++ [d], none, none, []⟩ : TipPhase) = ⟨W.active, none, none, []⟩ := by
    rw [active]
  have done (q : Nat → Word) (one : q 10 = g) := TipState.finish (q := q)
    (out := Undone p H K T.verdict i V (xs ++ [d])) (phase ▸ tip)
      (List.perm_append_comm.trans (undo_order.append_left _)) undo_cover enough
        fun W' R' calm => ⟨by rwa [one], rfl, calm.1.trans active, alike.trans calm.2, us, rfl,
          reason⟩
  have ⟨_, _, step⟩ := done (fun _ => g) rfl
  have keeps := step.moved.keeps
  clear tip step
  rv_run code' 616
  rv_run code'
  exact handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps
    (have ⟨W', R', step⟩ := done _ (by rv_fact)
    ⟨i, W', R', _, step⟩)

end BtcLean.Impl.ISA.RV64.Chain
