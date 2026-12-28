import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyEntry
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFrame
import BtcLean.Impl.ISA.X86.Chain.Tip.TipState

/-!
  # The state of the program during `ConnectTip` on x86-64

  Checked claims:
  * `ApplyState.aside`, `ApplyState.stored`, `ApplyState.perm`: the state after a step of the
    program in its own ranges, and with the ranges in another order.
  * `ApplyState.store`: the program stores a value in one of its variables.
  * `ApplyState.grant`: the description survives a request of a block.
  * `leads_applyPush`: a call pushes its return address.
  * `leads_applyCall`, `leads_applyBare`: a call of a function that gets some ranges of the
    program, or none.
  * `leads_applyJudge`: a call of a function that also gets the verdict of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipRun TipState TipReady TipTurns
  TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e ret pc mode code a v : Word}
  {c k z n j : Nat} {m0 m mid heap : Memory} {r u q : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us own rest as X S : List (Word × Nat)} {f f' : TipPhase}
  {out : TipPhase → TipClaim} {good : (Nat → Word) → Prop} {post : State → Prop}
  {found : TipPhase → (Nat → Word) → List (Word × Nat) → Word → Word → Memory → Prop}

/-- The state of the program in the phase `f`. The program has the ranges `own` and those of the
verdict, and the verdict has the given mode and code. -/
def ApplyState (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fs : Word) (r : Nat → Word) (m : Memory)
    (V : ChainView) (R ts : List (Word × Nat)) (i : Stage) (mode code : Word)
    (us : List (Word × Nat)) (f : TipPhase) (W : ChainView) (own : List (Word × Nat)) (n : Nat)
    (heap : Memory) : Prop :=
  TipState p lib H C K fs r m (applyDeep r)
    (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) f i W
      (own ++ verdictParts T.verdict us) n heap ∧ VerdictAt (user p) H T.verdict mode code us heap

/-- The order of the own ranges does not matter. -/
theorem ApplyState.perm
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n heap)
    (order : own.Perm as) :
    ApplyState p lib H C K T fs r m V R ts i mode code us f W as n heap :=
  have ⟨⟨V', R', calm, run⟩, reason⟩ := h
  ⟨⟨V', R', calm, run.perm (order.append_right _)⟩, reason⟩

/-- The saved registers, the host and the changes since the entry. -/
theorem ApplyState.base
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n heap)
    (base : Later (user p) m0 m) : TipSaved p lib fs r m heap ∧ Later (user p) m0 heap :=
  h.1.base base

/-- A range of the program is in use. -/
theorem ApplyState.owned
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n heap)
    {b : Word × Nat} (mem : b ∈ own) : H.Owned heap b.1 b.2 :=
  h.1.owned (List.mem_append_left _ mem)

/-- The state after a step of the program in the ranges `own` and on the stack. -/
theorem ApplyState.aside
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (step : Since H [] S j mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ S, Part q (applyDeep r) ∨ ∃ s ∈ own, Part q s) :
    ApplyState p lib H C K T fs r m V R ts i mode code us f W own (n + j) heap := by
  obtain ⟨state, reason⟩ := h
  refine ⟨state.aside step same fun q mem => (inside q mem).imp_right fun ⟨s, own, part⟩ =>
    ⟨s, by simp [own], part⟩, ?_⟩
  obtain ⟨_, _, _, run⟩ := state
  exact reason.settled (run.still (X := []) step (by simp) inside)

/-- The state after the store of values in the own ranges. -/
theorem ApplyState.stored
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, RV64.Span (writes p) q.1 q.2 ∧ ∃ s ∈ own, Part q s) :
    ApplyState p lib H C K T fs r m V R ts i mode code us f W own n heap :=
  h.aside (j := 0) (.changes step fun q mem =>
      have ⟨_, _, own, part⟩ := inside q mem
      used_part (h.owned own) part)
    (changes_frozen (p := user p) step fun q mem => (inside q mem).1)
    fun q mem => .inr (inside q mem).2

/-- The program stores a value in one of its variables. -/
theorem ApplyState.store
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (low : applyLow r ∈ own) (part : Part (a, 8) (applyLow r))
    (span : RV64.Span (writes p) a 8) :
    ApplyState p lib H C K T fs r m V R ts i mode code us f W own n
      (Btcd.RiscV.storeLE 8 mid a v) :=
  h.stored (changes_store (fun _ _ => rfl) .refl (.head _) _)
    (List.forall_mem_singleton.mpr ⟨span, _, low, part⟩)

/-- The state after a request of a block of memory. -/
theorem ApplyState.grant
    (h : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (step : H.Grant S mid heap k a) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ S, Part q (applyDeep r)) :
    ApplyState p lib H C K T fs r m V R ts i mode code us f W ((a, k) :: own) (n + units k)
      heap := by
  obtain ⟨state, reason⟩ := h
  refine ⟨state.grant step same inside, ?_⟩
  obtain ⟨_, _, _, run⟩ := state
  exact reason.settled (run.still (X := []) (Since.grant step) (by simp)
    fun q mem => .inl (inside q mem))

/-- The stack of a callee. -/
theorem apply_stack (u4 : u 4 = r 4 - 1488#64) : callStack 1044480 u = applyDeep r := by
  rw [callStack, u4, applyDeep, Prod.mk.injEq]
  exact ⟨by bv_decide, rfl⟩

/-- The stack below the return address, from the base of the stack of the function. -/
theorem apply_below (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e) :
    Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1047088) := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have all := entry.ready.stack
  rw [base] at all
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at all
  region

/-- The return address of a callee and its stack. -/
theorem apply_callee (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (u4 : u 4 = r 4 - 1488#64) :
    Shown (reads p) 8 (u 4, 8) ∧
      Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 1044480, 1044480 - 8) := by
  have below := apply_below entry
  have base : u 4 + 8#64 - BitVec.ofNat 64 1044480 = r 4 - 1045960#64 := by
    rw [u4]
    bv_decide
  rw [base, u4]
  change _ ∧ Owned (reads p) (writes p) 16 (r 4 - 1045960#64, 1044472)
  exact ⟨by region, by region⟩

private theorem returned (x : Word) : x - 1488#64 + 8#64 = x - 1480#64 := by bv_decide

/-- The address of a return address that the program pushes. -/
theorem apply_pushed (x : Word) : x + 18446744073709550128#64 = x - 1488#64 := by bv_decide

/-- A call pushes its return address `ret` on the stack. -/
theorem leads_applyPush {C' : TipRest H}
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C' K T fs r m V R ts i mode code us f W own n mid)
    (low : applyLow r ∈ own) (at_ : a = r 4 + 18446744073709550128#64)
    (next : ∀ heap, ApplyState p lib H C' K T fs r m V R ts i mode code us f W own n heap →
      Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64 → readLE heap (r 4 - 1488#64) 8 = ret →
        RangesKept H own mid heap → Leads p lib ⟨pc, u, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, Btcd.RiscV.storeLE 8 mid a ret, fs⟩ post := by
  rw [at_, apply_pushed]
  have stack := apply_below entry
  obtain ⟨heap, out⟩ : ∃ heap, heap = Btcd.RiscV.storeLE 8 mid (r 4 - 1488#64) ret := ⟨_, rfl⟩
  rw [← out]
  have step : Changes [(r 4 - 1488#64, 8)] mid heap := by
    rw [out]
    exact changes_store (fun _ _ => rfl) (by region) (.head _) _
  have below : Part (r 4 - 1488#64, 8) (applyDeep r) := by region
  have pushed : ApplyState p lib H C' K T fs r m V R ts i mode code us f W own n heap := by
    have ⟨_, _, _, run⟩ := state.1
    exact state.aside (j := 0) (.changes step (List.forall_mem_singleton.mpr
        (used_part (run.run.node.owned _ (.head _)) below)))
      (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr
        (show RV64.Span (writes p) (r 4 - 1488#64) 8 by region)))
      (List.forall_mem_singleton.mpr (.inl below))
  have used : RangesKept H own mid heap := by
    obtain ⟨_, _, _, run⟩ := state.1
    have mine (b : Word × Nat) (mem : b ∈ own) :=
      run.mine (b := b) (List.mem_append_left _ mem)
    exact Since.settled (gone := []) (.changes step (List.forall_mem_singleton.mpr
      (used_part (run.run.node.owned _ (.head _)) below))) (by simp) (fun b mem => (mine b mem).1)
        fun b mem t other => by
          obtain rfl := List.mem_singleton.mp other
          exact ((mine b mem).2 _ (.head _)).mono below
  exact next heap pushed (used.copies _ low) (by rw [out]; x_fact) used

/-- The program calls a function and lends it the ranges `X`. -/
theorem leads_applyCall
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (order : own.Perm (X ++ rest)) (low : applyLow r ∈ rest)
    (u4 : u 4 = r 4 - 1488#64) (df : Forward u)
    (back : readLE mid (r 4 - 1488#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' X u mid →
      TipTurns p lib H C K c i V' R' X pc u g mid fs out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q g' E heap, q 4 = r 4 - 1480#64 → Keeps saved q u → Forward q →
      Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64 → out f' q E heap →
        ApplyState p lib H C K T fs r m V R ts i mode code us f' W (E ++ rest) (n + c) heap →
          RangesKept H rest mid heap →
            Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  obtain ⟨tip, reason⟩ := state.perm order
  have form (E : List (Word × Nat)) : (E ++ rest) ++ verdictParts T.verdict us =
      [] ++ (E ++ (rest ++ verdictParts T.verdict us)) := by simp
  rw [form] at tip
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ⟨top, deep⟩ := apply_callee entry u4
  refine leads_tipCall tip entry.ready.later (apply_stack u4) (at_ ▸ link) top df deep
    entry.ready.room enough call off fun f' q g' E heap q4 saves forward state result settled _ =>
      ?_
  rw [← form] at state
  have q4' : q 4 = r 4 - 1480#64 := by rw [q4, u4, returned]
  have used : RangesKept H rest mid heap := settled.mono fun q mem => by simp [mem]
  rw [at_]
  exact next f' q g' E heap q4' saves forward (used.copies _ low) result
    ⟨state, reason.settled (settled.mono fun q mem => by simp [mem])⟩ used

/-- The program calls a function that gets no range of the program. -/
theorem leads_applyBare
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (low : applyLow r ∈ own) (u4 : u 4 = r 4 - 1488#64) (df : Forward u)
    (back : readLE mid (r 4 - 1488#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' [] u mid →
      TipDoes p lib H C K c f' i V' R' [] pc u g mid fs (Again [] good))
    (next : ∀ q g' heap, q 4 = r 4 - 1480#64 → Keeps saved q u → Forward q →
      Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64 → good q →
        ApplyState p lib H C K T fs r m V R ts i mode code us f' W own (n + c) heap →
          RangesKept H own mid heap →
            Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  refine leads_applyCall entry (X := []) state (.refl _) low u4 df back link enough call
    (fun f' q E heap ⟨_, same, _⟩ => same ▸ .nil)
    fun f' q g' E heap q4 saves forward copy ⟨phase, same, result⟩ state settled => ?_
  subst same phase
  exact next q g' heap q4 saves forward copy result state settled

/-- The program calls a function and lends it the ranges `X` and the verdict of the caller. -/
theorem leads_applyJudge
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (order : own.Perm (X ++ rest)) (low : applyLow r ∈ rest)
    (u4 : u 4 = r 4 - 1488#64) (df : Forward u)
    (back : readLE mid (r 4 - 1488#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' (X ++ verdictParts T.verdict us)
        u mid → VerdictAt (user p) H T.verdict mode code us mid →
      TipTurns p lib H C K c i V' R' (X ++ verdictParts T.verdict us) pc u g mid fs out)
    (split : ∀ f' q F heap, out f' q F heap → ∃ E us' mode' code',
      F = E ++ verdictParts T.verdict us' ∧ VerdictAt (user p) H T.verdict mode' code' us' heap ∧
        F.Pairwise Apart ∧ found f' q E mode' code' heap)
    (next : ∀ f' q g' E us' mode' code' heap, q 4 = r 4 - 1480#64 → Keeps saved q u → Forward q →
      Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64 → found f' q E mode' code' heap →
        ApplyState p lib H C K T fs r m V R ts i mode' code' us' f' W (E ++ rest) (n + c) heap →
          RangesKept H rest mid heap →
            Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state.perm order
  have form (E us : List (Word × Nat)) : ((E ++ rest) ++ verdictParts T.verdict us).Perm
      ([] ++ ((E ++ verdictParts T.verdict us) ++ rest)) := by
    rw [List.nil_append, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left E
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ⟨top, deep⟩ := apply_callee entry u4
  refine leads_tipCall ⟨V', R', calm, run.perm (form X us)⟩ entry.ready.later (apply_stack u4)
    (at_ ▸ link) top df deep entry.ready.room enough
    (fun V' R' calm ready => call V' R' calm ready reason)
    (fun f' q F heap result => have ⟨_, _, _, _, _, _, apart, _⟩ := split f' q F heap result
      apart) fun f' q g' F heap q4 saves forward state result settled _ => ?_
  obtain ⟨E, us', mode', code', rfl, reason', _, result⟩ := split f' q F heap result
  have ⟨V', R', calm, run⟩ := state
  have q4' : q 4 = r 4 - 1480#64 := by rw [q4, u4, returned]
  have used : RangesKept H rest mid heap := settled.mono fun q mem => by simp [mem]
  rw [at_]
  exact next f' q g' E us' mode' code' heap q4' saves forward (used.copies _ low) result
    ⟨⟨V', R', calm, run.perm (form E us').symm⟩, reason'⟩ used

end BtcLean.Impl.ISA.X86.Chain
