import BtcLean.Impl.ISA.RV64.Chain.Connect.EndParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectEnd

/-!
# A rejection of `ConnectBlock` that returns at once

Before its loop the function has no blocks of its own. A rejection there goes to the check of the
guard and returns.

Checked claims:

* `leads_leave`: from the check of the guard the call returns the value in its slot and changes no
  memory.
* `rejectLeave`: before the loop, the call returns false with the rejected state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c v code : Word} {pow : Consensus.PowParams}
  {s : ChainState} {block : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch}
  {t : FlagTree} {F F' : List (Word × Nat)} {spent total : Nat} {m m1 heap : Memory}
  {site : ConnectSite B K r pow s block e rest n c t F m}

/-- From the check of the guard the call returns the value in its slot. -/
theorem leads_leave (saved : ConnectEntry p lib cell r heap) (regs : CleanupRegs r u)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (connectStack r))
    (value : readLE heap (r 2 - 3080#64) 8 = v) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 312#64, u, heap⟩ fun out =>
      out.pc = r 1 ∧ out.regs 2 = r 2 ∧ Keeps CoreSha.saved out.regs r ∧ out.regs 10 = v ∧
        out.mem = heap := by
  obtain ⟨slotShown, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := saved.host
  have u2 := regs.u2
  have code' := connectReturns_loaded (saved.code .connectBlock)
  have sg := saved.sg
  have s1 := saved.s1
  have s8 := saved.s8
  have s9 := saved.s9
  have s18 := saved.s18
  have s19 := saved.s19
  have s20 := saved.s20
  have s21 := saved.s21
  have s22 := saved.s22
  have s23 := saved.s23
  have s24 := saved.s24
  have s25 := saved.s25
  have s26 := saved.s26
  have s27 := saved.s27
  rv_run code'
  rv_run code'
  rw [even_target _ link]
  refine .done ⟨?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · dsimp only
    rv_fact
  · dsimp only
    have kept := regs.kept
    clear u2
    rv_keeps
  · dsimp only
    rv_fact
  · rfl

/-- A rejection before the loop returns false, and the state is rejected. -/
theorem rejectLeave (site : ConnectSite B K r pow s block e rest n c t F m)
    (now : EarlyState V lib cell r K (connectOutside r n) F m s.utxos spent F' [] heap)
    (regs : CleanupRegs r u) (value : readLE heap (r 2 - 3080#64) 8 = 0#64)
    (rejected : RejectedState p H (r 12) code m1 heap)
    (caller : ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), H.Owned m1 q.1 q.2)
    (few : spent ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 312#64, u, heap⟩ (BlockRejected site total code) := by
  refine (leads_leave now.saved regs site.link site.stack value).mono ?_
  rintro out ⟨back, top, kept, result, same⟩
  refine ⟨s.utxos, F', m1, ⟨back, top, kept, result, same ▸ now.caches, spent, few, ?_⟩, ?_,
    caller⟩
  · rw [same]
    exact now.over
  · rw [same]
    exact rejected

end BtcLean.Impl.ISA.RV64.Chain
