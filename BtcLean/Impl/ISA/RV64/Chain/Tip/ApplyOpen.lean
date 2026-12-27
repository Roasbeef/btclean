import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyRegs

/-!
  # The start of `ConnectTip`

  Checked claims:
  * `leads_applyOpen`: the program saves its registers, checks that the entry comes after the tip,
    and asks for the time.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e : Word} {c k z : Nat} {m0 m : Memory}
  {r : Nat → Word} {V : ChainView} {R ts : List (Word × Nat)} {post : State → Prop}

private theorem tip_place (a e : Word) :
    a + (e - a + 18446744073709551608#64) = e - 8#64 := by bv_decide

private theorem tip_place' (a e : Word) :
    a + (e - a) + 18446744073709551608#64 = e - 8#64 := by bv_decide

set_option maxRecDepth 65536 in
/-- The program saves the registers and compares the tip with the entry before the new one. -/
private theorem apply_prologue
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (next : ∀ u heap, ApplyEarly K T cell r e u → u 1 = coreRV64ConnectTipBase + 122#64 →
      SelectSaved p lib cell r heap → Changes [topPart r] m heap →
        Leads p lib ⟨8791374#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase, r, m⟩ post := by
  have start := entry.ready.later
  have here' := entry.host.frozen start
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := here'
  have chain := entry.code.frozen start
  have here := entry.ready.node.chain
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have fields := here.fields
  have first := here.first
  have state := entry.state
  have verdict := entry.verdict
  have new := entry.entry
  have trace := entry.trace
  have pool := entry.pool
  obtain ⟨b, ending, real, shownTip, tipHere, tipGap⟩ := here.tip entry.last
  have clear := here.below.1
  have at_ := here.entries e entry.known
  have clearTip := here.below.2.2.2.2.2 e entry.known
  have shown := at_.shown
  have prev := at_.prev
  rw [entry.link] at prev
  have code' := (entry.act.frozen start) .connectTip
  rw [← tip_place' V.array b] at shownTip tipHere tipGap
  rv_run code'
  rw [ite_eq_right real.symm]
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun fin => SelectSaved p lib cell r fin ∧
    Changes [topPart r] m fin) ⟨⟨here', chain, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩, by region⟩ fun heap ⟨saved, step⟩ => next _ heap
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_keeps⟩ (by rv_fact; rfl) saved step

/-- The start of the function. The program has asked for the time. -/
theorem leads_applyOpen
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (next : ∀ u heap, ApplyEarly K T cell r e u →
      ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, none, none, []⟩ V (applyParts r) c heap → Later p m0 heap →
          Leads p lib ⟨coreRV64ConnectTipBase + 122#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase, r, m⟩ post := by
  refine apply_prologue entry fun u heap regs u1 saved step => ?_
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have run := TipRun.start entry.ready.begin apply_parts apply_off entry.reason.pairwise
    (by region) (by region) step saved
  have state : TipState p lib H C K cell r m (applyDeep r) (callStack 1048576 r ::
      (verdictParts T.verdict ts ++ nodeParts K V R)) ⟨V.active, none, none, []⟩ ⟨k, true, z⟩ V
        (applyParts r ++ verdictParts T.verdict ts) 0 heap := ⟨V, R, .refl, run⟩
  have reason : VerdictAt p H T.verdict 0#64 0#64 ts heap := by
    refine entry.reason.settled (Since.settled (gone := []) (.changes step ?_) (by simp)
      (fun q mem => (entry.ready.extra q mem).1) fun q mem => List.forall_mem_singleton.mpr
        (((entry.ready.extra q mem).2 _ (.head _)).mono (apply_parts _ (.tail _ (.head _)))))
    exact List.forall_mem_singleton.mpr (used_part (entry.ready.node.owned _ (.head _))
      (apply_parts _ (.tail _ (.head _))))
  have room : applyRoom c z = units 168 + units (48 * (z + 1)) + 40 * c := rfl
  refine leads_applyBare entry ⟨state, reason⟩ regs.1 u1 (by decide) (by omega)
    (fun _ _ _ ready => entry.calls.clock ready) fun q heap q2 saves _ state _ _ later => ?_
  rw [Nat.zero_add] at state
  exact next q heap (regs.kept q2 saves) state later

end BtcLean.Impl.ISA.RV64.Chain
