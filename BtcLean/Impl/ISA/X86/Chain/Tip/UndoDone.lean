import BtcLean.Impl.ISA.X86.Chain.Tip.TipEnd
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoRead

/-!
  # The end of Core's `DisconnectTip` on x86-64

  Checked claims:
  * `leads_undoTell`: the program tells other parts of the program about the block.
  * `leads_undoDone`: the program gives the block back, restores the registers and returns.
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
  {K : ChainPlace} {T : TipPlace} {fs d e s w : Word} {r u : Nat → Word} {g : Flags}
  {m0 m mid : Memory} {c most n : Nat} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)} {xs : List Word} {post : State → Prop}

/-- `DisconnectTip` returned true. The active chain is `ys`, and the verdict of the caller is still
the verdict on a valid block. -/
def Undone (p : Permissions) (H : Heap (UserData p)) (K : ChainPlace) (verdict : Word) (i : Stage)
    (V : ChainView) (ys : List Word) : NodeClaim := fun q i' V' _ E' heap =>
  (q 0).setWidth 8 ≠ 0#8 ∧ i' = i ∧ V'.active = ys ∧ Alike K V V' ∧
    ∃ ts, E' = verdictParts verdict ts ∧ VerdictAt (user p) H verdict 0#64 0#64 ts heap

/-- The program can add a reference to the block that it holds. -/
theorem UndoState.counted {V' : ChainView} {f : TipPhase} {h : HeldBlock} {own : List (Word × Nat)}
    (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f V' own n mid)
    (held : f.held = some h) (few : h.refs < 2 ^ 30) :
    Owned (reads p) (writes p) 4 (h.control + 8#64, 4) ∧
      readLE mid (h.control + 8#64) 4 = BitVec.ofNat 64 h.refs ∧
        ∀ heap, Changes [(h.control + 8#64, 4)] mid heap →
          readLE heap (h.control + 8#64) 4 = BitVec.ofNat 64 (h.refs + 1) →
            UndoState p lib H C K T fs r m i V R ts us
                { f with held := some { h with refs := h.refs + 1 } } V' own n heap ∧
              Settled H own mid heap ∧ Frozen (user p) mid heap := by
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨count, _, value, _⟩ := entry.calls.counts run.run.node held few
  refine ⟨count, value, fun heap step after => ?_⟩
  have same : Frozen (user p) mid heap := changes_frozen step
    (List.forall_mem_singleton.mpr
      (show RV64.Span (writes p) (h.control + 8#64) 4 by region))
  have ⟨next, _, settled⟩ := state.1.changed
    (f' := { f with held := some { h with refs := h.refs + 1 } }) step same fun _ _ node => by
    have ⟨_, inside, _, holds⟩ := entry.calls.counts node held few
    exact ⟨inside, holds step after⟩
  have used : Settled H own mid heap :=
    settled.mono fun q mem => List.mem_append_left _ mem
  exact ⟨⟨next, state.2.settled (settled.mono fun q mem => List.mem_append_right _ mem)⟩, used, same⟩

set_option maxRecDepth 65536 in
/-- The program adds a reference to the block, calls `BlockDisconnected` with a pointer to it, and
gives this reference back. -/
theorem leads_undoTell (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ W
      (undoParts r) n mid)
    (kept : UndoKept K r e s K.state w u mid) (u4 : u 4 = r 4 - 760#64)
    (enough : n + c + c ≤ undoRoom c most) (live : s ≠ 0#64)
    (next : ∀ q g heap, q 4 = r 4 - 760#64 → q 14 = u 14 → UndoKept K r e s K.state w q heap →
      UndoState p lib H C K T fs r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ W
        (undoParts r) (n + c + c) heap →
          Leads p lib ⟨coreAMD64DisconnectTipBase + 1295#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 1208#64, u, g, mid, fs⟩ post := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨stateShown, chainman, signalShown, signal⟩ := entry.calls.hears run.run.node
  have threadsShown : RV64.Span (reads p) 16514432#64 8 := entry.threads.1.shown.read
  have many : readLE mid 16514432#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  have signals := entry.signals
  have frame := kept.frame
  have tipReg := kept.tip
  have block := kept.block
  have stateReg := kept.other
  have body := kept.body
  x_run code'
  rw [ite_eq_right signals]
  x_run code'
  refine leads_pause (known := fun fin => Changes [undoPair r] mid fin ∧
    readLE fin (r 4 - 696#64) 8 = s + 16#64 ∧ readLE fin (r 4 - 688#64) 8 = s)
      ⟨by region, by x_fact, by x_fact⟩ fun fin ⟨step, first, second⟩ => ?_
  have state := state.stored (as := [undoLow r, undoPair r]) step
    (List.forall_mem_singleton.mpr
      ⟨show RV64.Span (writes p) (r 4 - 696#64) 16 by region, undoPair r, by simp, .refl⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have many' : readLE fin 16514432#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  have body' : readLE fin (r 4 - 728#64) 8 = s + 16#64 := by
    have := kept.body
    x_fact
  have slot' : readLE fin (r 4 - 736#64) 8 = w := by
    have := kept.slot
    x_fact
  have state' : readLE fin (r 4 - 720#64) 8 = K.state := by
    have := kept.state
    x_fact
  have ⟨counter, count, _⟩ := state.counted entry rfl (show 1 < 2 ^ 30 by decide)
  rw [ite_eq_right many]
  x_run code'
  obtain ⟨last, out⟩ : ∃ last, last = Btcd.RiscV.storeLE 4 fin (s + 8#64)
      (BitVec.setWidth 64 (1#32 + 1#32)) := ⟨_, rfl⟩
  rw [← out]
  have counting : Changes [(s + 8#64, 4)] fin last := by
    rw [out]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  have two : readLE last (s + 8#64) 4 = 2#64 := by
    rw [out]
    x_fact
    rfl
  have ⟨state, used, same⟩ := (state.counted entry rfl (show 1 < 2 ^ 30 by decide)).2.2 last
    counting two
  have copy : Copy fin last (r 4 - 696#64) (r 4 - 696#64) 16 := used.copies (undoPair r) (by simp)
  have one : readLE last (r 4 - 696#64) 8 = s + 16#64 := by x_fact
  have control : readLE last (r 4 - 696#64 + 8#64) 8 = s := by x_fact
  have low : undoLow r ∈ undoParts r := by simp [undoParts]
  have kept' := (kept.moved (q := u) fun _ _ => rfl).copied (q := u) (fun _ _ => rfl) kept.forward
    (by
      have stores : Copy mid fin (undoLow r).1 (undoLow r).1 64 := changes_copy step (by
        simp only [List.forall_mem_singleton]
        show Apart (r 4 - 696#64, 16) (r 4 - 760#64, 64)
        region)
      exact fun j lt => (used.copies _ low j lt).trans (stores j lt))
  clear copy
  refine leads_undoPush (s := s) (v := K.state) (w := w) entry state kept' (by x_keeps) rfl
    fun heap state kept back settled => ?_
  have pair : Copy last heap (r 4 - 696#64) (r 4 - 696#64) 16 :=
    settled.copies (undoPair r) (by simp)
  have one : readLE heap (r 4 - 696#64) 8 = s + 16#64 := by x_fact
  have control : readLE heap (r 4 - 696#64 + 8#64) 8 = s := by x_fact
  clear pair
  have own : Owned (reads p) (writes p) 8 (undoPair r) := by region
  refine leads_undoCall (s := s) (v := K.state) (w := w) entry (as := [undoLow r])
    (X := [undoPair r]) (bs := [undoVector r, undoBest r, undoHash r, undoView r,
      (r 4 - 656#64, 8), (r 4 - 584#64, 64), (r 4 - 1048568#64, 3328)])
    state kept (by simp) (by x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.announces ready rfl signals own one control (by x_fact)
      (by x_fact) (by x_fact)) (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
      fun f' q g' E heap q4 kept more state ⟨phase, same, _, back⟩ _ => ?_
  subst phase same
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have read : readLE heap (r 4 - 688#64) 8 = s := by x_fact
  have q14 : q 14 = u 14 := more.2.trans (by x_fact)
  have frame := kept.frame
  x_run code'
  rw [ite_eq_right live]
  x_run code'
  refine leads_undoPush (s := s) (v := K.state) (w := w) entry state ?held (fun _ _ => rfl) rfl
    fun heap state kept back _ => ?_
  case held => exact kept.moved (by x_keeps)
  refine leads_undoBare (s := s) (v := K.state) (w := w)
    (f' := ⟨xs ++ [d], none, undoHeld e s 1, []⟩) (good := fun _ => True) entry state kept
    (by simp) (by x_fact) back (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.drops ready rfl (by show 0 < 2; decide) (by x_fact))
    fun q g' heap q4 kept more' state _ _ => ?_
  exact next q _ _ q4 (more'.2.trans (by x_fact)) kept state

set_option maxRecDepth 65536 in
/-- The program gives the block back, restores the registers and returns. -/
theorem leads_undoDone {g0 : Flags}
    (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us ⟨xs ++ [d], none, undoHeld e s 1, []⟩ W
      (undoParts r) n mid)
    (kept : UndoKept K r e s K.state w u mid) (u4 : u 4 = r 4 - 760#64)
    (enough : n + c ≤ undoRoom c most) (good : (u 14).setWidth 8 ≠ 0#8)
    (active : W.active = xs ++ [d]) (alike : Alike K V W) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 1295#64, u, g, mid, fs⟩
      (Handed H ⟨coreAMD64DisconnectTipBase, r, g0, m, fs⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep (user p) H C.idle K (undoRoom c most) 1048576 V R
            (verdictParts T.verdict ts) (stackTop r) m
              (Undone p H K T.verdict i V (xs ++ [d])) q heap i' V' R' E') := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have block := kept.block
  have top : RV64.Span (reads p) (r 4) 8 := entry.ready.top.read
  x_run code'
  refine leads_undoPush (s := s) (v := K.state) (w := w) entry state ?held (fun _ _ => rfl) rfl
    fun heap state kept back _ => ?_
  case held => exact kept.moved (by x_keeps)
  refine leads_undoBare (s := s) (v := K.state) (w := w)
    (f' := ⟨xs ++ [d], none, none, []⟩) (good := fun _ => True) entry state kept
    (by simp [undoParts]) (by x_fact) back (by unfold Canonical; decide) enough (fun _ _ _ ready =>
      entry.calls.drops ready rfl (by show 0 < 1; decide) (by x_fact))
    fun q g' heap q4 kept more state _ _ => ?_
  have q14 : q 14 = u 14 := more.2.trans (by x_fact)
  have ⟨saved', later⟩ := state.base entry.ready.later
  obtain ⟨host, _, back', s5, s15, s14, s13, s12, s3, sg⟩ := saved'
  obtain ⟨guard, guardFixed, _, _, _⟩ := host
  have code' := (entry.act.frozen later) .disconnectTip
  have link := entry.ready.link
  have frame := kept.frame
  obtain ⟨tip, reason⟩ := state
  have phase : (⟨xs ++ [d], none, none, []⟩ : TipPhase) = ⟨W.active, none, none, []⟩ := by
    rw [active]
  have done (q : Nat → Word) (one : (q 0).setWidth 8 ≠ 0#8) := TipState.finish (q := q)
    (out := Undone p H K T.verdict i V (xs ++ [d])) (S := undoParts r)
      (E := verdictParts T.verdict us) (phase ▸ tip) List.perm_append_comm undo_cover enough
        fun W' R' calm => ⟨one, rfl, calm.1.trans active, alike.trans calm.2, us, rfl, reason⟩
  have ⟨_, _, step⟩ := done (fun _ => u 14) good
  have keeps := step.moved.keeps
  clear tip step
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_keeps) kept.forward keeps
    (have ⟨W', R', step⟩ := done _ ?answer
    ⟨i, W', R', _, step⟩)
  case answer => simpa [put, BitVec.setWidth_setWidth_of_le] using good

end BtcLean.Impl.ISA.X86.Chain
