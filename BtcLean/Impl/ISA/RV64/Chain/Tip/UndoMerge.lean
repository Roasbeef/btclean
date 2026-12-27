import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoCheck
import BtcLean.Impl.ISA.SameStore

/-!
  # The end of the coin view in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoMerge`: the program writes the coins of the view into the set of coins, and it calls
    the destructor of the hash table of the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s a : Word} {c most n : Nat} {m0 m mid heap : Memory}
  {r u : Nat → Word} {i : Stage} {V : ChainView} {R ts us : List (Word × Nat)} {xs ys : List Word}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program writes the view into the set of coins and removes the coins from the view. -/
theorem leads_undoMerge (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us
      ⟨V.active, undoLayer r ys, undoHeld e s 1, []⟩ V (undoRest r) n
        mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u) (u9 : u 9 = (undoView r).1)
    (enough : n + (c + c) ≤ undoRoom c most)
    (next : ∀ q heap cs, UndoRegs K T.pool cell r e s T.verdict q →
      ViewShell p H (undoView r).1 cs heap →
        UndoState p lib H C K T cell r m i V R ts us ⟨ys, none, undoHeld e s 1, []⟩ V
          ((undoView r :: chunkParts cs) ++ (undoRest r)) (n + c + c)
          heap → Leads p lib ⟨coreRV64DisconnectTipBase + 760#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 728#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoBare (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 738#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.merges ready rfl (by rv_fact)) fun q heap regs _ state good _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have face : readLE heap (r 2 - 576#64) 8 = 13519552#64 :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    entry.calls.face (l := ⟨r 2 - 576#64, some ys⟩) run.run.node rfl
  have table := entry.table.1.shown
  have word := (entry.table.1.first later 8 (Nat.le_refl 8)).trans entry.table.2
  rv_run code'
  rw [ite_eq_right good]
  rv_run code'
  rw [store_same (by rv_fact)]
  refine leads_undoCall (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 760#64)
    entry (as := []) (X := []) (bs := undoRest r) state (by undo_regs)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.calls.empties (l := ⟨r 2 - 576#64, some ys⟩) ready rfl (by rv_fact))
        (fun _ _ _ _ ⟨_, cs, same, shell⟩ => same ▸ shell.apart)
          fun f' q E out regs _ state ⟨phase, cs, same, shell⟩ _ => ?_
  subst phase same
  exact next q out cs regs shell state

end BtcLean.Impl.ISA.RV64.Chain
