import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyEntry
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyFrame
import BtcLean.Impl.ISA.RV64.Chain.Tip.RangesKept
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipState

/-!
  # The state of the program during `ConnectTip`

  Checked claims:
  * `ApplyState.aside`, `ApplyState.stored`, `ApplyState.perm`: the state after a step of the
    program in its own ranges, and with the ranges in another order.
  * `leads_applyCall`, `leads_applyBare`: a call of a function that gets some ranges of the
    program, or none.
  * `leads_applyJudge`: a call of a function that also gets the verdict of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e ret pc mode code : Word}
  {c k z n j : Nat} {m0 m mid heap : Memory} {r u q : Nat → Word} {i : Stage}
  {V W : ChainView} {R ts us own rest as X S : List (Word × Nat)} {f f' : TipPhase}
  {out : TipPhase → TipClaim} {good : (Nat → Word) → Prop} {post : State → Prop}
  {found : TipPhase → (Nat → Word) → List (Word × Nat) → Word → Word → Memory → Prop}

/-- The state of the program in the phase `f`. The program has the ranges `own` and those of the
verdict, and the verdict has the given mode and code. -/
def ApplyState (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (m : Memory)
    (V : ChainView) (R ts : List (Word × Nat)) (i : Stage) (mode code : Word)
    (us : List (Word × Nat)) (f : TipPhase) (W : ChainView) (own : List (Word × Nat)) (n : Nat)
    (heap : Memory) : Prop :=
  TipState p lib H C K cell r m (applyDeep r)
    (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) f i W
      (own ++ verdictParts T.verdict us) n heap ∧ VerdictAt p H T.verdict mode code us heap

/-- The order of the own ranges does not matter. -/
theorem ApplyState.perm
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap)
    (order : own.Perm as) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W as n heap :=
  have ⟨⟨V', R', calm, run⟩, reason⟩ := h
  ⟨⟨V', R', calm, run.perm (order.append_right _)⟩, reason⟩

/-- The host and the changes since the entry. -/
theorem ApplyState.base
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap)
    (base : Later p m0 m) : SelectSaved p lib cell r heap ∧ Later p m0 heap := h.1.base base

/-- The state after a step of the program in the ranges `as` and on the stack. -/
theorem ApplyState.aside
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (step : Since H [] S j mid heap) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q (applyDeep r) ∨ ∃ s ∈ own, Part q s) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + j) heap := by
  obtain ⟨state, reason⟩ := h
  refine ⟨state.aside step same fun q mem => (inside q mem).imp_right fun ⟨s, own, part⟩ =>
    ⟨s, by simp [own], part⟩, ?_⟩
  obtain ⟨_, _, _, run⟩ := state
  exact reason.settled (run.still (X := []) step (by simp) inside)

/-- The state after the store of values in the own ranges. -/
theorem ApplyState.stored
    (h : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, Span p.writable q.1 q.2 ∧ ∃ s ∈ own, Part q s) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap :=
  h.aside (j := 0) (.changes step fun q mem =>
      have ⟨_, s, own, part⟩ := inside q mem
      used_part (h.1.owned (b := s) (by simp [own])) part)
    (changes_frozen step fun q mem => (inside q mem).1) fun q mem => .inr (inside q mem).2

/-- The stack of a callee. -/
theorem apply_stack (u2 : u 2 = r 2 - 1760#64) : callStack 1044480 u = applyDeep r := by
  rw [callStack, u2, applyDeep, Prod.mk.injEq]
  exact ⟨by bv_decide, rfl⟩

/-- The program calls a function and lends it the ranges `X`. -/
theorem leads_applyCall
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (order : own.Perm (X ++ rest)) (u2 : u 2 = r 2 - 1760#64) (u1 : u 1 = ret)
    (link : ret.toNat % 2 = 0) (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' X u mid →
      TipTurns p lib H C K c i V' R' X pc u mid out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q E heap, q 2 = r 2 - 1760#64 → Keeps saved q u → out f' q E heap →
      ApplyState p lib H C K T cell r m V R ts i mode code us f' W (E ++ rest) (n + c) heap →
        RangesKept H rest mid heap → Host p lib cell heap → Later p m0 heap →
          Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  subst u1
  obtain ⟨tip, reason⟩ := state.perm order
  have form (E : List (Word × Nat)) : (E ++ rest) ++ verdictParts T.verdict us =
      [] ++ (E ++ (rest ++ verdictParts T.verdict us)) := by simp
  rw [form] at tip
  refine leads_tipCall tip entry.ready.later (apply_stack u2) link entry.ready.room enough call
    off fun f' q E heap q2 saves state result settled later => ?_
  rw [← form] at state
  refine next f' q E heap (q2.trans u2) saves result ⟨state, reason.settled
    (settled.mono fun q mem => by simp [mem])⟩ (settled.mono fun q mem => ?_)
      (state.base entry.ready.later).1.1 later
  simp [mem]

/-- The program calls a function that gets no range of the program. -/
theorem leads_applyBare
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (u2 : u 2 = r 2 - 1760#64) (u1 : u 1 = ret)
    (link : ret.toNat % 2 = 0) (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' [] u mid →
      TipDoes p lib H C K c f' i V' R' [] pc u mid (Again [] good))
    (next : ∀ q heap, q 2 = r 2 - 1760#64 → Keeps saved q u → good q →
      ApplyState p lib H C K T cell r m V R ts i mode code us f' W own (n + c) heap →
        RangesKept H own mid heap → Host p lib cell heap → Later p m0 heap →
          Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  refine leads_applyCall entry (X := []) state (.refl _) u2 u1 link enough call
    (fun f' q E heap ⟨_, same, _⟩ => same ▸ .nil)
    fun f' q E heap q2 saves ⟨phase, same, result⟩ state settled host later => ?_
  subst same phase
  exact next q heap q2 saves result state settled host later

/-- The program calls a function and lends it the ranges `X` and the verdict of the caller. -/
theorem leads_applyJudge
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (order : own.Perm (X ++ rest)) (u2 : u 2 = r 2 - 1760#64) (u1 : u 1 = ret)
    (link : ret.toNat % 2 = 0) (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' (X ++ verdictParts T.verdict us)
        u mid → VerdictAt p H T.verdict mode code us mid →
      TipTurns p lib H C K c i V' R' (X ++ verdictParts T.verdict us) pc u mid out)
    (split : ∀ f' q F heap, out f' q F heap → ∃ E us' mode' code',
      F = E ++ verdictParts T.verdict us' ∧ VerdictAt p H T.verdict mode' code' us' heap ∧
        F.Pairwise Apart ∧ found f' q E mode' code' heap)
    (next : ∀ f' q E us' mode' code' heap, q 2 = r 2 - 1760#64 → Keeps saved q u →
      found f' q E mode' code' heap →
        ApplyState p lib H C K T cell r m V R ts i mode' code' us' f' W (E ++ rest) (n + c) heap →
          RangesKept H rest mid heap → Host p lib cell heap → Later p m0 heap →
            Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  subst u1
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state.perm order
  have form (E us : List (Word × Nat)) : ((E ++ rest) ++ verdictParts T.verdict us).Perm
      ([] ++ ((E ++ verdictParts T.verdict us) ++ rest)) := by
    rw [List.nil_append, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left E
  refine leads_tipCall ⟨V', R', calm, run.perm (form X us)⟩ entry.ready.later (apply_stack u2) link
    entry.ready.room enough (fun V' R' calm ready => call V' R' calm ready reason)
      (fun f' q F heap result => have ⟨_, _, _, _, _, _, apart, _⟩ := split f' q F heap result
        apart) fun f' q F heap q2 saves state result settled later => ?_
  obtain ⟨E, us', mode', code', rfl, reason', _, result⟩ := split f' q F heap result
  have ⟨V', R', calm, run⟩ := state
  exact next f' q E us' mode' code' heap (q2.trans u2) saves result
    ⟨⟨V', R', calm, run.perm (form E us').symm⟩, reason'⟩
      (settled.mono fun q mem => by simp [mem]) (state.base entry.ready.later).1.1 later

end BtcLean.Impl.ISA.RV64.Chain
