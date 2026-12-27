import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoBlank

/-!
  # The calls in Core's `DisconnectTip` on RV64

  Checked claims:
  * `UndoRegs.kept`, `UndoMore.of`: a call keeps the registers of the program.
  * `undo_stack`: the stack of a callee.
  * `leads_undoCall`: the state after a call of a function that gets ranges of the program.
  * `leads_undoBare`: the state after a call of another function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s g w pc ret : Word} {c most n : Nat} {m0 m mid : Memory}
  {r u q : Nat → Word} {i : Stage} {V W : ChainView} {R ts us own as X bs : List (Word × Nat)}
  {xs : List Word} {f f' : TipPhase} {post : State → Prop} {out : TipPhase → TipClaim}
  {good : (Nat → Word) → Prop}

/-- A call keeps the registers of the program. -/
theorem UndoRegs.kept (h : UndoRegs K w cell r e s g u) (top : q 2 = u 2)
    (saves : Keeps saved q u) : UndoRegs K w cell r e s g q := by
  obtain ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩

/-- Prove `UndoRegs` for the registers after some instructions. The values of the registers before
are in the context. -/
macro (name := undoRegsTactic) "undo_regs" : tactic => `(tactic| exact ⟨by rv_fact, by rv_fact,
  by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)

/-- The four other saved registers of the program have the same values. -/
def UndoMore (q u : Nat → Word) : Prop := q 9 = u 9 ∧ q 24 = u 24 ∧ q 25 = u 25 ∧ q 26 = u 26

/-- A call keeps them. -/
theorem UndoMore.of (saves : Keeps saved q u) : UndoMore q u :=
  ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The stack of a callee. -/
theorem undo_stack (u2 : u 2 = r 2 - 912#64) : callStack 1044480 u = undoDeep r := by
  rw [callStack, u2, undoDeep, Prod.mk.injEq]
  exact ⟨by bv_decide, rfl⟩

/-- The program calls a function and lends it the ranges `X`. -/
theorem leads_undoCall (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f W (as ++ (X ++ bs)) n mid)
    (regs : UndoRegs K w cell r e s g u) (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (enough : n + c ≤ undoRoom c most)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' X u mid →
      TipTurns p lib H C K c i V' R' X pc u mid out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q E heap, UndoRegs K w cell r e s g q → UndoMore q u →
      UndoState p lib H C K T cell r m i V R ts us f' W (as ++ (E ++ bs)) (n + c) heap →
        out f' q E heap → RangesKept H (as ++ bs) mid heap →
          Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  subst u1
  obtain ⟨tip, reason⟩ := state
  have form : (as ++ (X ++ bs)) ++ verdictParts T.verdict us =
      as ++ (X ++ (bs ++ verdictParts T.verdict us)) := by simp
  rw [form] at tip
  refine leads_tipCall tip entry.ready.later (undo_stack regs.1) link entry.ready.room enough call
    off fun f' q E heap q2 saves state result settled _ => ?_
  have form : (as ++ (E ++ bs)) ++ verdictParts T.verdict us =
      as ++ (E ++ (bs ++ verdictParts T.verdict us)) := by simp
  rw [← form] at state
  refine next f' q E heap (regs.kept q2 saves) (.of saves) ⟨state, reason.settled
    (settled.mono fun q mem => by simp [mem])⟩ result (settled.mono fun q mem => ?_)
  simp only [List.mem_cons, List.mem_append] at mem ⊢
  tauto

/-- The program calls a function that gets no range of the program. -/
theorem leads_undoBare (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f W own n mid)
    (regs : UndoRegs K w cell r e s g u) (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (enough : n + c ≤ undoRoom c most)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' [] u mid →
      TipDoes p lib H C K c f' i V' R' [] pc u mid (Again [] good))
    (next : ∀ q heap, UndoRegs K w cell r e s g q → UndoMore q u →
      UndoState p lib H C K T cell r m i V R ts us f' W own (n + c) heap → good q →
        RangesKept H own mid heap →
          Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  subst u1
  exact leads_tipBare state.1 entry.ready.later (undo_stack regs.1) link entry.ready.room enough
    call fun q heap q2 saves next' result settled _ =>
      next q heap (regs.kept q2 saves) (.of saves) ⟨next', state.2.settled
        (settled.mono fun q mem => .tail _ (List.mem_append_right _ mem))⟩ result
          (settled.mono fun q mem => .tail _ (List.mem_append_left _ mem))

end BtcLean.Impl.ISA.RV64.Chain
