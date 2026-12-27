import BtcLean.Impl.ISA.X86.Chain.Tip.UndoState

/-!
  # The start of Core's `DisconnectTip` on x86-64

  Checked claims:
  * `leads_undoOpen`: the program saves the registers, finds the tip and requests a block for the
    record of the block that it is going to read.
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
  {K : ChainPlace} {T : TipPlace} {fs d e : Word} {c most : Nat} {m0 m : Memory}
  {r : Nat → Word} {f : Flags} {i : Stage} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word} {post : State → Prop}

/-- The registers and the variables before the program has the block. -/
def OpenedRegs (K : ChainPlace) (T : TipPlace) (r : Nat → Word) (e : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  u 4 = r 4 - 760#64 ∧ u 5 = r 4 - 8#64 ∧ u 12 = e ∧ u 15 = T.pool ∧ Forward u ∧
    readLE heap (r 4 - 720#64) 8 = K.state ∧ readLE heap (r 4 - 736#64) 8 = T.verdict

set_option maxRecDepth 65536 in
/-- The program saves the registers, finds the tip and calls the allocator. -/
private theorem undo_prologue (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (next : ∀ q g heap, q 4 = r 4 - 768#64 → q 7 = 128#64 → q 5 = r 4 - 8#64 → q 12 = e →
      q 15 = T.pool → Forward q → TipSaved p lib fs r m heap →
      Changes [(r 4 - 64#64, 64), undoLow r, (r 4 - 768#64, 8)] m heap →
      readLE heap (r 4 - 720#64) 8 = K.state → readLE heap (r 4 - 736#64) 8 = T.verdict →
      readLE heap (r 4 - 768#64) 8 = 4223735#64 →
        Leads p lib ⟨11531968#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase, r, f, m, fs⟩ post := by
  have ⟨⟨host, code, act, _, _, _, _⟩, _, ready, state, verdict, pool, _, _, active, old, tip,
    link⟩ := entry
  have start := ready.later
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have chain := code.frozen start
  have here := ready.node.chain
  have stack := ready.stack
  have df := ready.forward
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
  have first := here.first
  have last : V.active.getLast? = some e := by rw [active]; simp
  obtain ⟨b, ending, real, shownTip, tipHere, tipGap⟩ := here.tip last
  have shownTip : Shown (reads p) 8 (b - 8#64, 8) := shownTip
  have at_ := here.entries e tip
  have at_' := here.entries d old
  have shown : Shown (reads p) 8 (e, 152) := at_.shown
  have prev := at_.prev
  rw [link] at prev
  have shown' : Shown (reads p) 8 (d, 152) := at_'.shown
  have live : e ≠ 0#64 := host.live (by region)
  have live' : d ≠ 0#64 := host.live (by region)
  have clear := here.below.1
  have clearTip := here.below.2.2.2.2.2 e tip
  have code' := (act.frozen start) .disconnectTip
  x_run code'
  rw [ite_eq_right real]
  x_run code'
  rw [ite_eq_right live]
  x_run code'
  rw [ite_eq_right live']
  x_run code'
  refine leads_pause (known := fun fin => TipSaved p lib fs r m fin ∧
    Changes [(r 4 - 64#64, 64), undoLow r, (r 4 - 768#64, 8)] m fin ∧
    readLE fin (r 4 - 720#64) 8 = K.state ∧ readLE fin (r 4 - 736#64) 8 = T.verdict ∧
    readLE fin (r 4 - 768#64) 8 = 4223735#64)
      ⟨⟨host, chain, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact⟩, by region, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code' chain
  rintro heap ⟨saved, step, one, two, back⟩
  exact next _ _ heap (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    saved step one two back

/-- The start of the function. The program has requested the block at `s`. -/
theorem leads_undoOpen (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (next : ∀ q g heap s, q 4 = r 4 - 760#64 → q 5 = r 4 - 8#64 → q 12 = e → q 15 = T.pool →
      q 0 = s → Forward q → readLE heap (r 4 - 720#64) 8 = K.state →
      readLE heap (r 4 - 736#64) 8 = T.verdict → Owned (reads p) (writes p) 16 (s, 128) →
      H.block heap s 128 → (∀ b ∈ undoParts r, Apart (s, 128) b) →
      UndoState p lib H C K T fs r m i V R ts ts ⟨V.active, none, none, []⟩ V
        ((s, 128) :: undoParts r) (units 128) heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 103#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase, r, f, m, fs⟩ post := by
  refine undo_prologue entry fun u g heap u4 u7 u5 u12 u15 df saved step one two back => ?_
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have run := TipRun.start (Q := undoDeep r) (S := undoParts r)
    (Z := [undoLow r, (r 4 - 768#64, 8)]) entry.ready.begin undo_parts undo_off
    entry.reason.pairwise (by region) (by region) step (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by region, .inr ⟨_, .head _, .refl⟩⟩, by region, .inl (by region)⟩) saved
  have state : TipState p lib H C K fs r m (undoDeep r) (callStack 1048576 r ::
      (verdictParts T.verdict ts ++ nodeParts K V R)) ⟨V.active, none, none, []⟩ i V
        (undoParts r ++ verdictParts T.verdict ts) 0 heap := ⟨V, R, .refl, run⟩
  have reason : VerdictAt (user p) H T.verdict 0#64 0#64 ts heap := by
    have whole := entry.ready.node.owned _ (.head _)
    have inside : ∀ q ∈ [(r 4 - 64#64, 64), undoLow r, (r 4 - 768#64, 8)],
        Part q (callStack 1048576 r) := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    refine entry.reason.settled (Since.settled (gone := []) (.changes step fun q mem =>
      used_part whole (inside q mem)) (by simp)
      (fun q mem => (entry.ready.extra q mem).1) fun q mem b other =>
        ((entry.ready.extra q mem).2 _ (.head _)).mono (inside b other))
  have low : Part (u 4 - 4104#64, 4104) (undoDeep r) := by
    rw [u4]
    region
  have below : Owned (reads p) (writes p) 16 (r 4 - 768#64 - 4104#64, 4104) := by region
  have shown : Shown (reads p) 8 (r 4 - 768#64, 8) := by region
  have size : units 128 ≤ units 168 := by decide
  have ⟨_, _, keep, _, _⟩ := saved.1
  x_heap (leads_new (n := 128) entry.cover.heaps (some := Nat.succ_pos _)
    (small := by decide) (room := state.left (total := undoRoom c most) entry.ready.room (by
      unfold undoRoom
      omega))) with q out same kept grant
  have u5' : q 5 = r 4 - 8#64 := by x_fact
  have u12' : q 12 = e := by x_fact
  have u15' : q 15 = T.pool := by x_fact
  have u4' : q 4 = r 4 - 760#64 := by x_fact
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (a, 128) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have far : ∀ b ∈ undoParts r, Apart (a, 128) b := fun b mem =>
    fresh.apart (state.owned (List.mem_append_left _ mem))
  have low' : Part (u 4 + 18446744073709547520#64, 4096) (undoDeep r) := by
    rw [u4]
    region
  have step := Since.grant grant
  have slots : Copy heap out (r 4 - 760#64) (r 4 - 760#64) 64 :=
    step.copy (state.owned (b := undoLow r) (by simp))
      (List.forall_mem_singleton.mpr (by rw [u4]; region))
  refine next q _ out a u4' u5' u12' u15' q0 ‹Forward q› (by x_fact) (by x_fact) own grant.live far
    ⟨state.grant grant same (List.forall_mem_singleton.mpr low'), ?_⟩
  exact reason.settled (run.still (as := undoParts r) (X := []) step (by simp)
    (List.forall_mem_singleton.mpr (.inl low')))

end BtcLean.Impl.ISA.X86.Chain
