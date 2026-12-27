import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRun

/-!
  # The state of a program that changes the tip

  The lists of ranges of the node and its candidates change from call to call. The program only
  knows that the active chain and the flags of the blocks are the same.

  Checked claims:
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
  {cell pc : Word} {r u : Nat → Word} {m mid : Memory} {Q : Word × Nat}
  {rs own as bs X S : List (Word × Nat)} {f : TipPhase} {i : Stage} {V V' W : ChainView}
  {n c : Nat} {out : TipPhase → TipClaim} {post : State → Prop}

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

/-- The program calls a function of the node. It lends the ranges `X`, and the function returns
other ranges in their place. -/
theorem leads_tipCall (state : TipState p lib H C K cell r m Q rs f i V (as ++ (X ++ bs)) n mid)
    (stack : callStack 1044480 u = Q) (link : (u 1).toNat % 2 = 0)
    (room : ∃ j, H.room m (j + (n + c)))
    (call : ∀ V' R, Calm K V V' → TipReady p H C K m c f i V' R X u mid →
      TipTurns p lib H C K c i V' R X pc u mid out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q E heap, q 2 = u 2 → Keeps saved q u →
      TipState p lib H C K cell r m Q rs f' i V (as ++ (E ++ bs)) (n + c) heap →
        out f' q E heap → (∀ s ∈ topPart r :: (as ++ bs), Copy mid heap s.1 s.1 s.2) →
          Later p m heap → Leads p lib ⟨u 1, q, heap⟩ post) :
    Leads p lib ⟨pc, u, mid⟩ post := by
  obtain ⟨V', R, calm, run⟩ := state
  refine leads_handed (call V' R calm (run.ready stack link room)) run.saved.1.keep
    fun q heap q2 saves keeps ⟨f', i', W, R', E, step⟩ same => ?_
  obtain ⟨rfl, calm', result⟩ := step.out
  obtain ⟨run', copies⟩ := run.call step same stack (off f' q E heap result)
  exact next f' q E heap q2 saves ⟨W, R', calm.trans calm', run'⟩ result copies run'.run.later

/-- The program calls a function of the node that gets no range of the program. -/
theorem leads_tipBare {f' : TipPhase} {good : (Nat → Word) → Prop}
    (state : TipState p lib H C K cell r m Q rs f i V own n mid)
    (stack : callStack 1044480 u = Q) (link : (u 1).toNat % 2 = 0)
    (room : ∃ j, H.room m (j + (n + c)))
    (call : ∀ V' R, Calm K V V' → TipReady p H C K m c f i V' R [] u mid →
      TipDoes p lib H C K c f' i V' R [] pc u mid (Again [] good))
    (next : ∀ q heap, q 2 = u 2 → Keeps saved q u →
      TipState p lib H C K cell r m Q rs f' i V own (n + c) heap → good q →
        (∀ s ∈ topPart r :: own, Copy mid heap s.1 s.1 s.2) → Later p m heap →
          Leads p lib ⟨u 1, q, heap⟩ post) : Leads p lib ⟨pc, u, mid⟩ post := by
  have form : own ++ ([] ++ []) = own := by simp
  refine leads_tipCall (as := own) (X := []) (bs := []) (form.symm ▸ state) stack link room call
    (fun f' q E heap ⟨_, same, _⟩ => same ▸ .nil) fun f' q E heap q2 saves state
      ⟨phase, same, result⟩ copies later => ?_
  subst same phase
  exact next q heap q2 saves (form ▸ state) result (List.append_nil own ▸ copies) later

end BtcLean.Impl.ISA.RV64.Chain
