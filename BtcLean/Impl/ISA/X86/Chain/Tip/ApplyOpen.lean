import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyEarly
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyState

/-!
  # The start of Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyOpen`: the program saves its registers, checks that the entry comes after the tip,
    and asks for the time.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls
  TipRun TipState TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e : Word} {c k z : Nat} {m0 m : Memory}
  {r : Nat → Word} {f : Flags} {V : ChainView} {R ts : List (Word × Nat)} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program saves the registers, compares the tip with the entry before the new one and calls
the clock. -/
private theorem apply_prologue
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (next : ∀ q g heap, q 4 = r 4 - 1488#64 → q 5 = r 4 - 8#64 → q 12 = e →
      q 13 = T.verdict → q 3 = r 1 → Forward q → TipSaved p lib fs r m heap →
      Changes [(r 4 - 64#64, 64), applyLow r, (r 4 - 1488#64, 8)] m heap →
      readLE heap (r 4 - 1424#64) 8 = K.state → readLE heap (r 4 - 1456#64) 8 = T.trace →
      readLE heap (r 4 - 1464#64) 8 = T.pool →
      readLE heap (r 4 - 1488#64) 8 = coreAMD64ConnectTipBase + 105#64 →
        Leads p lib ⟨11581472#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase, r, f, m, fs⟩ post := by
  have start := entry.ready.later
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  have chain := entry.code.frozen start
  have here := entry.ready.node.chain
  have stack := entry.ready.stack
  have df := entry.ready.forward
  have state := entry.state
  have verdict := entry.verdict
  have new := entry.entry
  have trace := entry.trace
  have pool := entry.pool
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
  have first := here.first
  obtain ⟨b, ending, real, shownTip, tipHere, tipGap⟩ := here.tip entry.last
  have shownTip : Shown (reads p) 8 (b - 8#64, 8) := shownTip
  have at_ := here.entries e entry.known
  have shown : Shown (reads p) 8 (e, 152) := at_.shown
  have prev := at_.prev
  rw [entry.link] at prev
  have live : e ≠ 0#64 := entry.host.live (by region)
  have clear := here.below.1
  have clearTip := here.below.2.2.2.2.2 e entry.known
  have code' := (entry.act.frozen start) .connectTip
  x_run code'
  rw [ite_eq_right real.symm]
  x_run code'
  x_run code'
  refine leads_pause (known := fun fin => TipSaved p lib fs r m fin ∧
    Changes [(r 4 - 64#64, 64), applyLow r, (r 4 - 1488#64, 8)] m fin ∧
    readLE fin (r 4 - 1424#64) 8 = K.state ∧ readLE fin (r 4 - 1456#64) 8 = T.trace ∧
    readLE fin (r 4 - 1464#64) 8 = T.pool ∧ readLE fin (r 4 - 1488#64) 8 = 4303401#64)
      ⟨⟨entry.host, chain, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact, by x_fact⟩, by region, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code' chain
  rintro heap ⟨saved, step, one, two, three, back⟩
  exact next _ _ heap (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    saved step one two three back

/-- The start of the function. The program has asked for the time. -/
theorem leads_applyOpen
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyEarly K T r e q heap →
      ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, none, none, []⟩ V (applyParts r) c heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 105#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase, r, f, m, fs⟩ post := by
  refine apply_prologue entry fun u g heap u4 u5 u12 u13 u3 df saved step one two three back => ?_
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have run := TipRun.start (Q := applyDeep r) (S := applyParts r)
    (Z := [applyLow r, (r 4 - 1488#64, 8)]) entry.ready.begin apply_parts apply_off
    entry.reason.pairwise (by region) (by region) step (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by region, .inr ⟨_, by simp, .refl⟩⟩, by region, .inl (by region)⟩) saved
  have state : TipState p lib H C K fs r m (applyDeep r) (callStack 1048576 r ::
      (verdictParts T.verdict ts ++ nodeParts K V R)) ⟨V.active, none, none, []⟩ ⟨k, true, z⟩ V
        (applyParts r ++ verdictParts T.verdict ts) 0 heap := ⟨V, R, .refl, run⟩
  have reason : VerdictAt (user p) H T.verdict 0#64 0#64 ts heap := by
    have whole := entry.ready.node.owned _ (.head _)
    have inside : ∀ q ∈ [(r 4 - 64#64, 64), applyLow r, (r 4 - 1488#64, 8)],
        Part q (callStack 1048576 r) := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    refine entry.reason.settled (Since.settled (gone := []) (.changes step fun q mem =>
      used_part whole (inside q mem)) (by simp)
      (fun q mem => (entry.ready.extra q mem).1) fun q mem b other =>
        ((entry.ready.extra q mem).2 _ (.head _)).mono (inside b other))
  have room : applyRoom c z = units 128 + units (48 * (z + 1)) + 40 * c := rfl
  refine leads_applyBare entry ⟨state, reason⟩ (by simp) (by x_fact) df back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
    fun q g fin q4 saves forward copy _ state _ => ?_
  rw [Nat.zero_add] at state
  have early : ApplyEarly K T r e u heap := ⟨u5, u12, u13, u3, df, one, two, three⟩
  exact next q g fin q4 (early.copied saves forward copy) state

end BtcLean.Impl.ISA.X86.Chain
