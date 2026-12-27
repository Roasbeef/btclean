import BtcLean.Impl.ISA.X86.Chain.Tip.TipCalls
import BtcLean.Impl.ISA.X86.Chain.Tip.TipState

/-!
  # The new tip in Core's `ConnectTip` and `DisconnectTip` on x86-64

  Checked claims:
  * `leads_tipSettle`: after the call of `SetTip` the active chain is the chain of the coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes TipRun
  TipState TipCalls
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs e : Word} {r u : Nat → Word} {g : Flags}
  {m0 m mid : Memory} {Q : Word × Nat} {rs own : List (Word × Nat)} {f : TipPhase} {i : Stage}
  {V : ChainView} {n c total : Nat} {post : State → Prop}

/-- The program calls `SetTip` for the last entry of the chain of the coins. -/
theorem leads_tipSettle (calls : TipCalls p lib H C K T fs m0 c)
    (state : TipState p lib H C K fs r m Q rs f i V own n mid)
    (base : Later (user p) m0 m) (stack : callStack 1044480 u = Q)
    (link : Canonical (readLE mid (u 4) 8)) (top : Shown (reads p) 8 (u 4, 8)) (df : Forward u)
    (deep : Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 1044480, 1044480 - 8))
    (room : ∃ j, H.room m (j + total)) (enough : n + c ≤ total) (chain : NextChain K V f.coins e)
    (u7 : u 7 = K.state + 88#64) (u6 : u 6 = e)
    (next : ∀ q g' heap W, q 4 = u 4 + 8#64 → Keeps saved q u → Forward q → W.active = f.coins →
      Alike K V W → TipState p lib H C K fs r m Q rs f i W own (n + c) heap →
        RangesKept H (topPart r :: own) mid heap → Later (user p) m0 heap →
          Leads p lib ⟨readLE mid (u 4) 8, q, g', heap, fs⟩ post) :
    Leads p lib ⟨4639104#64, u, g, mid, fs⟩ post := by
  obtain ⟨V', R, calm, run⟩ := state
  have form : own ++ ([] ++ []) = own := by simp
  rw [← form] at run
  have ready := run.ready stack link top df deep (room_less room enough)
  have chain' : NextChain K V' f.coins e := by rwa [NextChain, calm.1]
  refine leads_handed (calls.settles { ready with later := base.trans ready.later } chain' u7 u6)
    run.saved.1.keep fun q g' heap q4 saves forward keeps ⟨i', W, R', E, step⟩ same => ?_
  obtain ⟨rfl, active, alike, rfl⟩ := step.out
  obtain ⟨run', _⟩ := run.call step same stack .nil
  have settled := run.called step stack
  rw [form] at run'
  rw [List.append_nil] at settled
  exact next q g' heap W q4 saves forward active (calm.2.trans alike) ⟨W, R', .refl, run'⟩ settled
    (base.trans run'.run.later)

end BtcLean.Impl.ISA.X86.Chain
