import BtcLean.Impl.ISA.RV64.Chain.Step.RoomLess
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRun

/-!
  # The state of a program that changes the tip

  The lists of ranges of the node and its candidates change from call to call. The program only
  knows that the active chain and the flags of the blocks are the same.

  Checked claims:
  * `CallReady.begin`: at the entry the program is in the phase between two changes.
  * `TipState.aside`, `TipState.stored`, `TipState.grant`: the state after steps of the program.
  * `leads_tipCall`: the state after the call of a function of the node.
  * `leads_tipBare`: the same for a function that gets no range of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {cell pc : Word} {r u : Nat → Word} {m0 m mid heap : Memory} {Q b : Word × Nat}
  {rs R own as bs X S : List (Word × Nat)} {f : TipPhase} {i : Stage} {V V' W : ChainView}
  {n c k total : Nat} {a : Word} {out : TipPhase → TipClaim} {post : State → Prop}

/-- A comparison with itself. -/
theorem Calm.refl : Calm K V V := ⟨rfl, .refl⟩

/-- Two comparisons in a row. -/
theorem Calm.trans (h : Calm K V V') (k : Calm K V' W) : Calm K V W :=
  ⟨k.1.trans h.1, h.2.trans k.2⟩

/-- The program is in the phase `f`. The active chain and the flags of the blocks are those of the
state `V`. The program has the ranges `own`, and it has used at most `n` units of the room. -/
def TipState (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (cell : Word) (r : Nat → Word) (m : Memory) (Q : Word × Nat)
    (rs : List (Word × Nat)) (f : TipPhase) (i : Stage) (V : ChainView) (own : List (Word × Nat))
    (n : Nat) (heap : Memory) : Prop :=
  ∃ V' R, Calm K V V' ∧ TipRun p lib H (C.at f) K cell r m Q rs i V' R own n heap

/-- At the entry of the function the set of coins fits the active chain. -/
theorem CallReady.begin (h : CallReady p H C.idle K m0 c k i V R X r m) :
    CallReady p H (C.at ⟨V.active, none, none, []⟩) K m0 c k i V R X r m :=
  { h with node := { h.node with rest := h.node.rest } }

/-- The state after a step of the program in its own ranges and on the stack. -/
theorem TipState.aside (h : TipState p lib H C K cell r m Q rs f i V own n mid)
    (step : Since H [] S c mid heap) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q Q ∨ ∃ s ∈ own, Part q s) :
    TipState p lib H C K cell r m Q rs f i V own (n + c) heap :=
  have ⟨V', R, calm, run⟩ := h
  ⟨V', R, calm, run.aside step same inside⟩

/-- The state after the store of values in the own ranges. -/
theorem TipState.stored (h : TipState p lib H C K cell r m Q rs f i V own n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, Span p.writable q.1 q.2 ∧ ∃ s ∈ own, Part q s) :
    TipState p lib H C K cell r m Q rs f i V own n heap :=
  have ⟨V', R, calm, run⟩ := h
  ⟨V', R, calm, run.stored step inside⟩

/-- The state after a request of a block. -/
theorem TipState.grant (h : TipState p lib H C K cell r m Q rs f i V own n mid)
    (step : H.Grant S mid heap k a) (same : Frozen p mid heap) (inside : ∀ q ∈ S, Part q Q) :
    TipState p lib H C K cell r m Q rs f i V ((a, k) :: own) (n + units k) heap :=
  have ⟨V', R, calm, run⟩ := h
  ⟨V', R, calm, run.grant step same inside⟩

/-- The saved registers, the host and the changes since the entry. -/
theorem TipState.base (h : TipState p lib H C K cell r m Q rs f i V own n heap)
    (base : Later p m0 m) : SelectSaved p lib cell r heap ∧ Later p m0 heap :=
  have ⟨_, _, _, run⟩ := h
  ⟨run.saved, base.trans run.run.later⟩

/-- The room that is left. -/
theorem TipState.left (h : TipState p lib H C K cell r m Q rs f i V own n heap)
    (room : ∃ j, H.room m (j + total)) (enough : n + k ≤ total) : ∃ j, H.room heap (j + k) :=
  have ⟨_, _, _, run⟩ := h
  run.run.left (room_less room enough)

/-- A range of the program is in use. -/
theorem TipState.owned (h : TipState p lib H C K cell r m Q rs f i V own n heap)
    (mem : b ∈ own) : H.Owned heap b.1 b.2 :=
  have ⟨_, _, _, run⟩ := h
  (run.mine mem).1

/-- The program calls a function of the node. It lends the ranges `X`, and the function returns
other ranges in their place. -/
theorem leads_tipCall (state : TipState p lib H C K cell r m Q rs f i V (as ++ (X ++ bs)) n mid)
    (base : Later p m0 m) (stack : callStack 1044480 u = Q) (link : (u 1).toNat % 2 = 0)
    (room : ∃ j, H.room m (j + total)) (enough : n + c ≤ total)
    (call : ∀ V' R, Calm K V V' → TipReady p H C K m0 c f i V' R X u mid →
      TipTurns p lib H C K c i V' R X pc u mid out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q E heap, q 2 = u 2 → Keeps saved q u →
      TipState p lib H C K cell r m Q rs f' i V (as ++ (E ++ bs)) (n + c) heap →
        out f' q E heap → RangesKept H (topPart r :: (as ++ bs)) mid heap →
          Later p m0 heap → Leads p lib ⟨u 1, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  obtain ⟨V', R, calm, run⟩ := state
  have ready := run.ready stack link (room_less room enough)
  refine leads_handed (call V' R calm { ready with later := base.trans ready.later })
    run.saved.1.keep fun q heap q2 saves keeps ⟨f', i', W, R', E, step⟩ same => ?_
  obtain ⟨rfl, calm', result⟩ := step.out
  obtain ⟨run', _⟩ := run.call step same stack (off f' q E heap result)
  exact next f' q E heap q2 saves ⟨W, R', calm.trans calm', run'⟩ result
    (run.called step stack) (base.trans run'.run.later)

/-- The program calls a function of the node that gets no range of the program. -/
theorem leads_tipBare {f' : TipPhase} {good : (Nat → Word) → Prop}
    (state : TipState p lib H C K cell r m Q rs f i V own n mid)
    (base : Later p m0 m) (stack : callStack 1044480 u = Q) (link : (u 1).toNat % 2 = 0)
    (room : ∃ j, H.room m (j + total)) (enough : n + c ≤ total)
    (call : ∀ V' R, Calm K V V' → TipReady p H C K m0 c f i V' R [] u mid →
      TipDoes p lib H C K c f' i V' R [] pc u mid (Again [] good))
    (next : ∀ q heap, q 2 = u 2 → Keeps saved q u →
      TipState p lib H C K cell r m Q rs f' i V own (n + c) heap → good q →
        RangesKept H (topPart r :: own) mid heap → Later p m0 heap →
          Leads p lib ⟨u 1, q, heap⟩ post) : Leads p lib ⟨pc, u, mid⟩ post := by
  have form : own ++ ([] ++ []) = own := by simp
  refine leads_tipCall (as := own) (X := []) (bs := []) (form.symm ▸ state) base stack
    link room enough call (fun f' q E heap ⟨_, same, _⟩ => same ▸ .nil)
    fun f' q E heap q2 saves state
      ⟨phase, same, result⟩ settled later => ?_
  subst same phase
  exact next q heap q2 saves (form ▸ state) result (List.append_nil own ▸ settled) later

end BtcLean.Impl.ISA.RV64.Chain
