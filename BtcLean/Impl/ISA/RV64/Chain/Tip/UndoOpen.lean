import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipState
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoEntry
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoFrame

/-!
  # The start of Core's `DisconnectTip` on RV64

  Checked claims:
  * `UndoState.aside`, `UndoState.stored`: the state after steps of the program.
  * `leads_undoOpen`: the program saves the registers, finds the tip and requests a block for the
    record of the block that it is going to read.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s : Word} {c most n : Nat} {m0 m : Memory} {r : Nat → Word} {i : Stage}
  {V : ChainView} {R ts : List (Word × Nat)} {xs : List Word} {f : TipPhase}
  {own as bs S us : List (Word × Nat)} {mid heap : Memory} {V' : ChainView} {k : Nat}
  {post : State → Prop}

/-- The state of the program in the phase `f`. The program has the ranges `own` and those of the
verdict, and this is still the verdict on a valid block. -/
def UndoState (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (m : Memory) (i : Stage)
    (V : ChainView) (R ts us : List (Word × Nat)) (f : TipPhase) (V' : ChainView)
    (own : List (Word × Nat)) (n : Nat) (heap : Memory) : Prop :=
  TipState p lib H C K cell r m (undoDeep r)
    (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) f i V'
      (own ++ verdictParts T.verdict us) n heap ∧ VerdictAt p H T.verdict 0#64 0#64 us heap

/-- The saved registers, the host and the changes since the entry. -/
theorem UndoState.base (h : UndoState p lib H C K T cell r m i V R ts us f V' own n heap)
    (base : Later p m0 m) : SelectSaved p lib cell r heap ∧ Later p m0 heap := h.1.base base

/-- The state after a step of the program in the ranges `as` and on the stack. -/
theorem UndoState.aside
    (h : UndoState p lib H C K T cell r m i V R ts us f V' (as ++ bs) n mid)
    (step : Since H [] S k mid heap) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q (undoDeep r) ∨ ∃ s ∈ as, Part q s) :
    UndoState p lib H C K T cell r m i V R ts us f V' (as ++ bs) (n + k) heap := by
  obtain ⟨state, reason⟩ := h
  refine ⟨state.aside step same fun q mem => (inside q mem).imp_right fun ⟨s, own, part⟩ =>
    ⟨s, by simp [own], part⟩, ?_⟩
  obtain ⟨_, _, _, run⟩ := state
  rw [List.append_assoc] at run
  exact reason.settled ((run.still (X := []) step (by simp) inside).mono fun _ mem =>
    List.mem_append_right _ mem)

/-- The state after the store of values in the ranges `as`. -/
theorem UndoState.stored
    (h : UndoState p lib H C K T cell r m i V R ts us f V' (as ++ bs) n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, Span p.writable q.1 q.2 ∧ ∃ s ∈ as, Part q s) :
    UndoState p lib H C K T cell r m i V R ts us f V' (as ++ bs) n heap :=
  h.aside (k := 0) (.changes step fun q mem =>
      have ⟨_, s, own, part⟩ := inside q mem
      used_part (h.1.owned (b := s) (by simp [own])) part)
    (changes_frozen step fun q mem => (inside q mem).1) fun q mem => .inr (inside q mem).2

/-- The registers before the program has the block. -/
def OpenedRegs (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 912#64 ∧ u 18 = K.state ∧ u 19 = e ∧ u 20 = T.verdict ∧ u 21 = T.pool ∧
    u 22 = cell ∧ Keeps [3, 4] u r

private theorem tip_place (a e : Word) :
    a + (e - a + 18446744073709551608#64) = e - 8#64 := by bv_decide

private theorem tip_place' (a e : Word) :
    a + (e - a) + 18446744073709551608#64 = e - 8#64 := by bv_decide

set_option maxRecDepth 65536 in
/-- The program saves the registers and finds the tip. -/
private theorem undo_prologue (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (next : ∀ u heap, OpenedRegs K T cell r e u → u 1 = coreRV64DisconnectTipBase + 122#64 →
      u 10 = 168#64 → SelectSaved p lib cell r heap → Changes [topPart r] m heap →
        Leads p lib ⟨8750862#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase, r, m⟩ post := by
  have ⟨⟨host, code, act, _, _, _, _, _⟩, _, ready, state, verdict, pool, _, _, active, old, tip,
    link⟩ := entry
  have start := ready.later
  have here' := host.frozen start
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := here'
  have chain := code.frozen start
  have here := ready.node.chain
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := ready.stack
  have fields := here.fields
  have first := here.first
  have last : V.active.getLast? = some e := by rw [active]; simp
  obtain ⟨b, ending, real, shownTip, tipHere, tipGap⟩ := here.tip last
  have clear := here.below.1
  have clearTip := here.below.2.2.2.2.2 e tip
  have at_ := here.entries e tip
  have at_' := here.entries d old
  have shown := at_.shown
  have prev := at_.prev
  rw [link] at prev
  have shown' := at_'.shown
  have live : e ≠ 0#64 := here'.live (by region)
  have live' : d ≠ 0#64 := here'.live (by region)
  have code' := (act.frozen start) .disconnectTip
  rw [← tip_place V.array b] at shownTip tipHere tipGap
  rv_run code'
  rw [ite_eq_right real]
  rv_run code'
  rw [ite_eq_right live]
  rv_run code'
  rw [ite_eq_right live']
  rv_run code'
  refine leads_pause (known := fun fin => SelectSaved p lib cell r fin ∧
    Changes [topPart r] m fin) ⟨⟨here', chain, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩, by region⟩ fun heap ⟨saved, step⟩ => next _ heap
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
          (by rv_fact; rfl) (by rv_fact) saved step

/-- The start of the function. The program has requested the block at `s`. -/
theorem leads_undoOpen (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (next : ∀ u heap s, OpenedRegs K T cell r e u → u 10 = s →
      Owned p.readable p.writable 16 (s, 168) → H.block heap s 168 →
        UndoState p lib H C K T cell r m i V R ts ts ⟨V.active, none, none, []⟩ V
          ((s, 168) :: tipUndoRanges r) (units 168) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 122#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase, r, m⟩ post := by
  refine undo_prologue entry fun u heap regs u1 u10 saved step => ?_
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨host, _⟩ := saved
  have run := TipRun.start entry.ready.begin undo_parts undo_off entry.reason.pairwise (by region)
    (by region) step saved
  have state : TipState p lib H C K cell r m (undoDeep r) (callStack 1048576 r ::
      (verdictParts T.verdict ts ++ nodeParts K V R)) ⟨V.active, none, none, []⟩ i V
        (tipUndoRanges r ++ verdictParts T.verdict ts) 0 heap := ⟨V, R, .refl, run⟩
  have reason : VerdictAt p H T.verdict 0#64 0#64 ts heap := by
    refine entry.reason.settled (Since.settled (gone := []) (.changes step ?_) (by simp)
      (fun q mem => (entry.ready.extra q mem).1) fun q mem => List.forall_mem_singleton.mpr
        (((entry.ready.extra q mem).2 _ (.head _)).mono (undo_parts _ (.tail _ (.head _)))))
    exact List.forall_mem_singleton.mpr (used_part (entry.ready.node.owned _ (.head _))
      (undo_parts _ (.tail _ (.head _))))
  have ⟨u2, u18, u19, u20, u21, u22, keeps⟩ := regs
  have keep := host.keep
  rv_heap (leads_new (n := 168) entry.cover.heaps (some := Nat.succ_pos _)
    (small := by decide) (room := state.left (total := undoRoom c most) entry.ready.room (by
      unfold undoRoom
      omega))) with q out same kept grant
  have low : Part (u 2 - 4096#64, 4096) (undoDeep r) := by
    rw [u2]
    region
  refine next q out _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩ rfl (granted_own grant) grant.live
      ⟨state.grant grant same (List.forall_mem_singleton.mpr low), ?_⟩
  obtain ⟨_, _, _, run⟩ := state
  exact reason.settled (run.still (as := tipUndoRanges r) (X := []) (.grant grant) (by simp)
    (List.forall_mem_singleton.mpr (.inl low)))

end BtcLean.Impl.ISA.RV64.Chain
