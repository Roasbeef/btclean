import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipState
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoEntry
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoFrame

/-!
  # The start of Core's `DisconnectTip` on RV64

  Checked claims:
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
  {own : List (Word × Nat)} {heap : Memory} {post : State → Prop}

/-- The state of the program in the phase `f`. -/
abbrev UndoState (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (m : Memory) (i : Stage)
    (V : ChainView) (R ts : List (Word × Nat)) (f : TipPhase) (V' : ChainView)
    (own : List (Word × Nat)) (n : Nat) (heap : Memory) : Prop :=
  TipState p lib H C K cell r m (undoDeep r)
    (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) f i V' own n heap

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
  have ⟨host, code, act, _, _, _, ready, state, verdict, pool, _, _, active, old, tip, link,
    _, _, _⟩ := entry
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
        UndoState p lib H C K T cell r m i V R ts ⟨V.active, none, none, []⟩ V
          ((s, 168) :: (undoParts r ++ verdictParts T.verdict ts)) (units 168) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 122#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase, r, m⟩ post := by
  refine undo_prologue entry fun u heap regs u1 u10 saved step => ?_
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨host, _⟩ := saved
  have state : UndoState p lib H C K T cell r m i V R ts ⟨V.active, none, none, []⟩ V
      (undoParts r ++ verdictParts T.verdict ts) 0 heap :=
    ⟨V, R, .refl, .start entry.ready.begin undo_parts undo_off entry.reason.pairwise (by region)
      (by region) step saved⟩
  have ⟨u2, u18, u19, u20, u21, u22, keeps⟩ := regs
  have keep := host.keep
  rv_heap (leads_new (n := 168) entry.cover.heaps (some := Nat.succ_pos _)
    (small := by decide) (room := state.left (total := undoRoom c most) entry.ready.room (by
      unfold undoRoom
      omega))) with q out same kept grant
  have low : Part (u 2 - 4096#64, 4096) (undoDeep r) := by
    rw [u2]
    region
  exact next q out _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩ rfl (granted_own grant) grant.live
      (state.grant grant same (List.forall_mem_singleton.mpr low))

end BtcLean.Impl.ISA.RV64.Chain
