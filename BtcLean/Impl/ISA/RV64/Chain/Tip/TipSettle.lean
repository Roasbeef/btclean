import BtcLean.Impl.ISA.RV64.Chain.Tip.TipCalls
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipState

/-!
  # The new tip in Core's `ConnectTip` and `DisconnectTip` on RV64

  Checked claims:
  * `leads_tipSettle`: after the call of `SetTip` the active chain is the chain of the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell e : Word} {r u : Nat → Word} {m0 m mid : Memory} {Q : Word × Nat}
  {rs own : List (Word × Nat)} {f : TipPhase} {i : Stage} {V : ChainView} {n c total : Nat}
  {post : State → Prop}

/-- The program calls `SetTip` for the last entry of the chain of the coins. -/
theorem leads_tipSettle (calls : TipCalls p lib H C K T m0 c)
    (state : TipState p lib H C K cell r m Q rs f i V own n mid)
    (base : Later p m0 m) (stack : callStack 1044480 u = Q) (link : (u 1).toNat % 2 = 0)
    (room : ∃ j, H.room m (j + total)) (enough : n + c ≤ total) (chain : NextChain K V f.coins e)
    (u10 : u 10 = K.state + 88#64) (u11 : u 11 = e)
    (next : ∀ q heap W, q 2 = u 2 → Keeps saved q u → W.active = f.coins → Alike K V W →
      TipState p lib H C K cell r m Q rs f i W own (n + c) heap →
        RangesKept H (topPart r :: own) mid heap → Leads p lib ⟨u 1, q, heap⟩ post) :
    Leads p lib ⟨3332688#64, u, mid⟩ post := by
  obtain ⟨V', R, calm, run⟩ := state
  have form : own ++ ([] ++ []) = own := by simp
  rw [← form] at run
  have ready := run.ready stack link (room_less room enough)
  have chain' : NextChain K V' f.coins e := by rwa [NextChain, calm.1]
  refine leads_handed (calls.settles { ready with later := base.trans ready.later } chain' u10 u11)
    run.saved.1.keep fun q heap q2 saves keeps ⟨i', W, R', E, step⟩ same => ?_
  obtain ⟨rfl, active, alike, rfl⟩ := step.out
  obtain ⟨run', _⟩ := run.call step same stack .nil
  have settled := run.called step stack
  rw [form] at run'
  rw [List.append_nil] at settled
  exact next q heap W q2 saves active (calm.2.trans alike) ⟨W, R', .refl, run'⟩ settled

end BtcLean.Impl.ISA.RV64.Chain
