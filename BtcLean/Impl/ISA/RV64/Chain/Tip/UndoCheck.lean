import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoRead

/-!
  # The change of the coin view in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoCheck`: the program compares the hash of the last block of the view with that of the
    tip, and it removes the effect of the block from the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s a : Word} {c most n : Nat} {m0 m mid heap : Memory}
  {r u : Nat → Word} {i : Stage} {V : ChainView} {R ts us : List (Word × Nat)} {xs : List Word}
  {post : State → Prop}

/-- The four words of a hash. -/
private theorem HashIs.words (h : HashIs T e a m) :
    readLE m a 8 = T.hash e 0 ∧ readLE m (a + 8#64) 8 = T.hash e 1 ∧
      readLE m (a + 16#64) 8 = T.hash e 2 ∧ readLE m (a + 24#64) 8 = T.hash e 3 :=
  ⟨by have := h 0 (by decide); rwa [Nat.mul_zero, BitVec.add_zero] at this, h 1 (by decide),
    h 2 (by decide), h 3 (by decide)⟩

set_option maxRecDepth 65536 in
/-- The program compares the two hashes. -/
private theorem check_hashes (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us
      ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V
        (undoRest r) n mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u) (u9 : u 9 = (undoView r).1)
    (enough : n + (c + c) ≤ undoRoom c most)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q → q 9 = (undoView r).1 →
      UndoState p lib H C K T cell r m i V R ts us
        ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V
          (undoRest r) (n + c + c) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 712#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 418#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have last : V.active.getLast? = some e := by rw [entry.active]; simp
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoCall (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 434#64) entry
    (as := [undoLow r, undoPair r, undoVector r]) (X := [undoBest r])
    (bs := [undoHash r, (r 2 - 640#64, 64), (r 2 - 1048576#64, 3184)])
      state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.calls.bests ready rfl last (by region) (by rv_fact) (by rv_fact))
        (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
          fun f' q E heap regs ⟨q9, _, _, _⟩ state ⟨phase, same, best⟩ _ => ?_
  subst phase same
  replace q9 : q 9 = (undoView r).1 := q9.trans u9
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have shown : Shown p.readable 8 (e, 152) :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    (run.run.node.chain.entries e entry.tip).shown
  rv_run code'
  refine leads_undoCall (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 448#64) entry
    (as := [undoLow r, undoPair r, undoVector r, undoBest r]) (X := [undoHash r])
    (bs := [(r 2 - 640#64, 64), (r 2 - 1048576#64, 3184)])
      state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.calls.names ready entry.tip (by region) (by rv_fact) (by rv_fact))
        (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
          fun f' q E out regs ⟨out9, _, _, _⟩ state ⟨phase, same, hash⟩ copies => ?_
  subst phase same
  have copy : Copy heap out (r 2 - 704#64) (r 2 - 704#64) 32 := copies.copies (undoBest r) (by simp)
  have ⟨a0, a1, a2, a3⟩ := best.words
  have ⟨b0, b1, b2, b3⟩ := hash.words
  have c0 : readLE out (r 2 - 704#64) 8 = T.hash e 0 := by rv_fact
  have c1 : readLE out (r 2 - 704#64 + 8#64) 8 = T.hash e 1 := by rv_fact
  have c2 : readLE out (r 2 - 704#64 + 16#64) 8 = T.hash e 2 := by rv_fact
  have c3 : readLE out (r 2 - 704#64 + 24#64) 8 = T.hash e 3 := by rv_fact
  clear copy
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  iterate 4 rv_run code' 712
  exact next _ out (by undo_regs) (by rv_fact) state

/-- The tip in the chain of the view. -/
private theorem undo_layer (h : V.active = xs ++ [d, e]) :
    undoLayer r V.active = some ⟨(undoView r).1, some (xs ++ [d, e])⟩ := by rw [h]

set_option maxRecDepth 65536 in
/-- The program checks that the view shows the coins after the tip, and it removes the effect of
the tip from the view. -/
theorem leads_undoCheck (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us
      ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V
        (undoRest r) n mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u) (u9 : u 9 = (undoView r).1)
    (enough : n + (c + c + c) ≤ undoRoom c most)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q → q 9 = (undoView r).1 →
      UndoState p lib H C K T cell r m i V R ts us
        ⟨V.active, undoLayer r (xs ++ [d]), undoHeld e s 1, []⟩ V
          (undoRest r) (n + c + c + c) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 728#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 418#64, u, mid⟩ post := by
  refine check_hashes entry state regs u9 (by omega) fun u mid regs u9 state => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoBare (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 724#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.undoes ready rfl rfl (undo_layer entry.active) entry.old entry.tip entry.link
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap regs ⟨q9, _⟩ state q10 _ => ?_
  replace q9 : q 9 = (undoView r).1 := q9.trans u9
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code' 728
  exact next _ heap (by undo_regs) (by rv_fact) state

end BtcLean.Impl.ISA.RV64.Chain
