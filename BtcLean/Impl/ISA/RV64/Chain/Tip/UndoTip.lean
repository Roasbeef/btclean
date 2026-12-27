import BtcLean.Impl.ISA.RV64.Chain.Tip.TipSettle
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoPool

/-!
  # The new tip in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoTip`: the program makes the entry before the tip the new tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s g w ret : Word} {c most n : Nat} {m0 m mid : Memory}
  {r u : Nat → Word} {i : Stage} {V : ChainView} {R ts us own : List (Word × Nat)}
  {xs : List Word} {f : TipPhase} {post : State → Prop}

/-- The program calls `SetTip` for the entry before the tip. -/
private theorem undo_settle (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V own n mid)
    (regs : UndoRegs K w cell r e s g u) (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (enough : n + c ≤ undoRoom c most) (coins : f.coins = xs ++ [d])
    (u10 : u 10 = K.state + 88#64) (u11 : u 11 = d)
    (next : ∀ q heap W, UndoRegs K w cell r e s g q → W.active = xs ++ [d] → Alike K V W →
      UndoState p lib H C K T cell r m i V R ts us f W own (n + c) heap →
        Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨3332688#64, u, mid⟩ post := by
  subst u1
  have chain : NextChain K V f.coins d :=
    ⟨entry.old, .inl ⟨xs, e, coins, entry.active, entry.link⟩⟩
  exact leads_tipSettle entry.calls.toTipCalls state.1 entry.ready.later (undo_stack regs.1) link
    entry.ready.room enough chain u10 u11 fun q heap W q2 saves active alike tip settled =>
      next q heap W (regs.kept q2 saves) (active.trans coins) alike ⟨tip, state.2.settled
        (settled.mono fun q mem => .tail _ (List.mem_append_right _ mem))⟩

set_option maxRecDepth 65536 in
/-- The program calls `SetTip` and `UpdateTip` for the entry before the tip. -/
theorem leads_undoTip (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V (undoBack r) n mid)
    (regs : UndoRegs K w cell r e s g u) (enough : n + c + c ≤ undoRoom c most)
    (coins : f.coins = xs ++ [d])
    (next : ∀ q heap W, UndoRegs K w cell r e s g q → W.active = xs ++ [d] → Alike K V W →
      UndoState p lib H C K T cell r m i V R ts us f W (undoBack r) (n + c + c) heap →
        Leads p lib ⟨coreRV64DisconnectTipBase + 1114#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 1092#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨shown, prev⟩ : Shown p.readable 8 (e, 152) ∧ readLE mid (e + 8#64) 8 = d :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    have at_ := run.run.node.chain.entries e entry.tip
    ⟨at_.shown, at_.prev.trans entry.link⟩
  rv_run code'
  refine undo_settle (s := s) (w := w) (g := g) (ret := coreRV64DisconnectTipBase + 1104#64) entry
    state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) coins (by rv_fact) (by rv_fact)
      fun q heap W regs active alike state => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have prev : readLE heap (e + 8#64) 8 = d :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    (run.run.node.chain.entries e entry.tip).prev.trans entry.link
  rv_run code'
  refine leads_undoBare (s := s) (w := w) (g := g) (ret := coreRV64DisconnectTipBase + 1114#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun W' _ calm ready =>
      have same : W'.active = xs ++ [d] := calm.1.trans active
      entry.calls.reports (e := d) ready (coins.trans same.symm) (by rw [same]; simp) (by rv_fact)
        (by rv_fact)) fun q heap regs _ state _ _ => ?_
  exact next q heap W regs active alike state

end BtcLean.Impl.ISA.RV64.Chain
