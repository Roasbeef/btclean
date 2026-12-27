import BtcLean.Impl.ISA.X86.Chain.Tip.TipSettle
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoCall

/-!
  # The new tip in Core's `DisconnectTip` on x86-64

  Checked claims:
  * `leads_undoTip`: the program makes the entry before the tip the new tip.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes TipCalls
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e s z w : Word} {r u : Nat → Word} {g : Flags}
  {m0 m mid : Memory} {c most k : Nat} {i : Stage} {V : ChainView}
  {R ts us : List (Word × Nat)} {xs : List Word} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program calls `SetTip` and `UpdateTip` for the entry before the tip. -/
theorem leads_undoTip (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f V (undoParts r) k mid)
    (kept : UndoKept K r e s z w u mid) (u4 : u 4 = r 4 - 760#64)
    (enough : k + c + c ≤ undoRoom c most) (coins : f.coins = xs ++ [d])
    (next : ∀ q g heap W, q 4 = r 4 - 760#64 → q 14 = u 14 → UndoKept K r e s K.state w q heap →
      W.active = xs ++ [d] → Alike K V W →
      UndoState p lib H C K T fs r m i V R ts us f W (undoParts r) (k + c + c) heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 1208#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 1174#64, u, g, mid, fs⟩ post := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨shown, prev⟩ : Shown (reads p) 8 (e, 152) ∧ readLE mid (e + 8#64) 8 = d :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    have at_ := run.run.node.chain.entries e entry.tip
    ⟨at_.shown, at_.prev.trans entry.link⟩
  have frame := kept.frame
  have tipReg := kept.tip
  have stateSlot := kept.state
  x_run code'
  refine leads_undoPush (s := s) (v := K.state) (w := w) entry state ?held (fun _ _ => rfl) rfl
    fun heap state kept back _ => ?_
  case held =>
    have forward := kept.forward
    have block := kept.block
    have body := kept.body
    have slot := kept.slot
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by unfold Forward; x_fact, by x_fact,
      by x_fact, by x_fact⟩
  have chain : NextChain K V f.coins d :=
    ⟨entry.old, .inl ⟨xs, e, coins, entry.active, entry.link⟩⟩
  have at_ : readLE heap (r 4 - 768#64) 8 = coreAMD64DisconnectTipBase + 1195#64 := back
  refine leads_tipSettle (e := d) entry.calls.toTipCalls state.1 entry.ready.later
    (undo_stack (by x_fact)) ?link ?top kept.forward ?deep entry.ready.room (by omega) chain
    (by x_fact) (by x_fact) fun q g' heap' W q4 saves df active alike state' settled later' => ?_
  case link =>
    rw [show _ = readLE heap (r 4 - 768#64) 8 from congrArg (readLE heap · 8) (by x_fact), at_]
    unfold Canonical; decide
  case top => exact (undo_callee entry (by x_fact)).1
  case deep => exact (undo_callee entry (by x_fact)).2
  have low : undoLow r ∈ undoParts r := by simp [undoParts]
  have used : RangesKept H (undoParts r) heap heap' :=
    settled.mono fun q mem => .tail _ (List.mem_append_left _ mem)
  have after : UndoState p lib H C K T fs r m i V R ts us f W (undoParts r) (k + c) heap' :=
    ⟨state', state.2.settled
      (settled.mono fun q mem => .tail _ (List.mem_append_right _ mem))⟩
  have kept' := kept.copied saves df (used.copies _ low)
  have q4' : q 4 = r 4 - 760#64 := by
    rw [q4]
    x_fact
  have q14 : q 14 = u 14 := by
    rw [saves 14 (by decide)]
    x_fact
  rw [show _ = readLE heap (r 4 - 768#64) 8 from congrArg (readLE heap · 8) (by x_fact), at_]
  have ⟨_, later''⟩ := after.base entry.ready.later
  have code' := (entry.act.frozen later'') .disconnectTip
  have prev : readLE heap' (e + 8#64) 8 = d :=
    have ⟨⟨_, _, _, run⟩, _⟩ := after
    (run.run.node.chain.entries e entry.tip).prev.trans entry.link
  have frame := kept'.frame
  have tipReg := kept'.tip
  have stateSlot := kept'.state
  have r15 := kept'.other
  x_run code'
  refine leads_undoPush (s := s) (v := K.state) (w := w) entry after ?held (fun _ _ => rfl) rfl
    fun heap'' state kept back _ => ?_
  case held => exact kept'.moved (by x_keeps)
  refine leads_undoBare (s := s) (v := K.state) (w := w) (f' := f) (good := fun _ => True)
    entry state kept low (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun W' _ calm ready => ?_)
    fun q' g'' last q4'' kept'' more state'' _ _ => ?_
  · have same : W'.active = xs ++ [d] := calm.1.trans (active.trans coins)
    exact entry.calls.reports (e := d) ready (coins.trans same.symm) (by rw [same]; simp)
      (by x_fact) (by x_fact)
  exact next q' g'' last W q4'' (more.2.trans (by x_fact)) kept'' (active.trans coins) alike state''

end BtcLean.Impl.ISA.X86.Chain
