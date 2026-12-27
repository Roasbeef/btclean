import BtcLean.Impl.ISA.RV64.Chain.Tip.TipState
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Tip.TipRun
import BtcLean.Impl.ISA.X86.Chain.Tip.TipStep

/-!
  # The state of a program on x86-64 that changes the tip of the active chain

  The program calls functions of the node in several phases. After each call the node has some
  state with the same active chain and the same flags of the blocks.

  Checked claims:
  * `TipState.aside`, `TipState.stored`, `TipState.grant`: the description survives a step of the
    program.
  * `leads_tipCall`, `leads_tipBare`: it survives a call of a function of the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes TipRun
  TipState
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {fs pc : Word} {r u : Nat → Word} {g : Flags} {m0 m mid heap : Memory}
  {Q b : Word × Nat} {rs R own as bs X S : List (Word × Nat)} {f : TipPhase} {i : Stage}
  {V : ChainView} {n c k total : Nat} {a : Word} {out : TipPhase → TipClaim}
  {post : State → Prop}

/-- The program is in the phase `f`. The active chain and the flags of the blocks are those of the
state `V`. The program has the ranges `own`, and it has used at most `n` units of the room. -/
def TipState (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (fs : Word) (r : Nat → Word) (m : Memory) (Q : Word × Nat)
    (rs : List (Word × Nat)) (f : TipPhase) (i : Stage) (V : ChainView) (own : List (Word × Nat))
    (n : Nat) (heap : Memory) : Prop :=
  ∃ V' R, Calm K V V' ∧ TipRun p lib H (C.at f) K fs r m Q rs i V' R own n heap

/-- At the entry of the function the set of coins fits the active chain. -/
theorem CallReady.begin (h : CallReady p H C.idle K m0 c k i V R X r m) :
    CallReady p H (C.at ⟨V.active, none, none, []⟩) K m0 c k i V R X r m :=
  { h with node := { h.node with rest := h.node.rest } }

/-- The state after a step of the program in its own ranges and on the stack. -/
theorem TipState.aside (h : TipState p lib H C K fs r m Q rs f i V own n mid)
    (step : Since H [] S c mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ S, Part q Q ∨ ∃ s ∈ own, Part q s) :
    TipState p lib H C K fs r m Q rs f i V own (n + c) heap :=
  have ⟨V', R, calm, run⟩ := h
  ⟨V', R, calm, run.aside step same inside⟩

/-- The state after the store of values in the own ranges. -/
theorem TipState.stored (h : TipState p lib H C K fs r m Q rs f i V own n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, RV64.Span (writes p) q.1 q.2 ∧ ∃ s ∈ own, Part q s) :
    TipState p lib H C K fs r m Q rs f i V own n heap :=
  have ⟨V', R, calm, run⟩ := h
  ⟨V', R, calm, run.stored step inside⟩

/-- The state after a request of a block. -/
theorem TipState.grant (h : TipState p lib H C K fs r m Q rs f i V own n mid)
    (step : H.Grant S mid heap k a) (same : Frozen (user p) mid heap) (inside : ∀ q ∈ S, Part q Q) :
    TipState p lib H C K fs r m Q rs f i V ((a, k) :: own) (n + units k) heap :=
  have ⟨V', R, calm, run⟩ := h
  ⟨V', R, calm, run.grant step same inside⟩

/-- The saved registers, the host and the changes since the entry. -/
theorem TipState.base (h : TipState p lib H C K fs r m Q rs f i V own n heap)
    (base : Later (user p) m0 m) : TipSaved p lib fs r m heap ∧ Later (user p) m0 heap :=
  have ⟨_, _, _, run⟩ := h
  ⟨run.saved, base.trans run.run.later⟩

/-- The room that is left. -/
theorem TipState.left (h : TipState p lib H C K fs r m Q rs f i V own n heap)
    (room : ∃ j, H.room m (j + total)) (enough : n + k ≤ total) : ∃ j, H.room heap (j + k) :=
  have ⟨_, _, _, run⟩ := h
  run.run.left (room_less room enough)

/-- A range of the program is in use. -/
theorem TipState.owned (h : TipState p lib H C K fs r m Q rs f i V own n heap)
    (mem : b ∈ own) : H.Owned heap b.1 b.2 :=
  have ⟨_, _, _, run⟩ := h
  (run.mine mem).1

/-- The program calls a function of the node. It lends the ranges `X`, and the function returns
other ranges in their place. -/
theorem leads_tipCall (state : TipState p lib H C K fs r m Q rs f i V (as ++ (X ++ bs)) n mid)
    (base : Later (user p) m0 m) (stack : callStack 1044480 u = Q)
    (link : Canonical (readLE mid (u 4) 8)) (top : Shown (reads p) 8 (u 4, 8)) (df : Forward u)
    (deep : Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 1044480, 1044480 - 8))
    (room : ∃ j, H.room m (j + total)) (enough : n + c ≤ total)
    (call : ∀ V' R, Calm K V V' → TipReady p H C K m0 c f i V' R X u mid →
      TipTurns p lib H C K c i V' R X pc u g mid fs out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q g' E heap, q 4 = u 4 + 8#64 → Keeps saved q u → Forward q →
      TipState p lib H C K fs r m Q rs f' i V (as ++ (E ++ bs)) (n + c) heap →
        out f' q E heap → RangesKept H (topPart r :: (as ++ bs)) mid heap →
          Later (user p) m0 heap →
            Leads p lib ⟨readLE mid (u 4) 8, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  obtain ⟨V', R, calm, run⟩ := state
  have ready := run.ready stack link top df deep (room_less room enough)
  refine leads_handed (call V' R calm { ready with later := base.trans ready.later })
    run.saved.1.keep
    fun q g' heap q4 saves forward keeps ⟨f', i', W, R', E, step⟩ same => ?_
  obtain ⟨rfl, calm', result⟩ := step.out
  obtain ⟨run', _⟩ := run.call step same stack (off f' q E heap result)
  exact next f' q g' E heap q4 saves forward ⟨W, R', calm.trans calm', run'⟩ result
    (run.called step stack) (base.trans run'.run.later)

/-- The program calls a function of the node that gets no range of the program. -/
theorem leads_tipBare {f' : TipPhase} {good : (Nat → Word) → Prop}
    (state : TipState p lib H C K fs r m Q rs f i V own n mid)
    (base : Later (user p) m0 m) (stack : callStack 1044480 u = Q)
    (link : Canonical (readLE mid (u 4) 8)) (top : Shown (reads p) 8 (u 4, 8)) (df : Forward u)
    (deep : Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 1044480, 1044480 - 8))
    (room : ∃ j, H.room m (j + total)) (enough : n + c ≤ total)
    (call : ∀ V' R, Calm K V V' → TipReady p H C K m0 c f i V' R [] u mid →
      TipDoes p lib H C K c f' i V' R [] pc u g mid fs (Again [] good))
    (next : ∀ q g' heap, q 4 = u 4 + 8#64 → Keeps saved q u → Forward q →
      TipState p lib H C K fs r m Q rs f' i V own (n + c) heap → good q →
        RangesKept H (topPart r :: own) mid heap → Later (user p) m0 heap →
          Leads p lib ⟨readLE mid (u 4) 8, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  have form : own ++ ([] ++ []) = own := by simp
  refine leads_tipCall (as := own) (X := []) (bs := []) (form.symm ▸ state) base stack
    link top df deep room enough call (fun f' q E heap ⟨_, same, _⟩ => same ▸ .nil)
    fun f' q g' E heap q4 saves forward state
      ⟨phase, same, result⟩ settled later => ?_
  subst same phase
  exact next q g' heap q4 saves forward (form ▸ state) result
    (List.append_nil own ▸ settled) later

end BtcLean.Impl.ISA.X86.Chain
