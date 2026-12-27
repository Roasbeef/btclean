import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunFault
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.EmptyState
import BtcLean.Impl.ISA.RV64.Chain.StringDispose

/-!
# The end of the state object in the loop of `ConnectBlock`

The state object of a transaction has two strings. Without a verdict both are empty, so the
destructor has no block to return.

Checked claims:

* `textDrop`: the end of one of the strings changes nothing that the function needs.
* `runDrops`: the end of the state object after the check of the relative locks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a b : Word} {C : ConnectContext} {K F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i fees cost : Nat} {txs : List Tx}
  {e : Word × BlockHeader} {rest : Branch} {m heap : Memory} {post : State → Prop}

/-- The call of the destructor for one of the two empty strings. -/
theorem textDrop (cover : lib.Covers (heapLibrary H)) (site : RunSite p lib r C K txs e rest b m)
    (link : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 3120#64)
    (place : w 10 = r 2 - 488#64 ∨ w 10 = r 2 - 456#64) (kept : Keeps runKept w u)
    (state : EmptyState p H (txState r) heap)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (k : ∀ q out, q 2 = r 2 - 3120#64 → Keeps CoreSha.saved q w → EmptyState p H (txState r) out →
      RunState V lib cell r C K F m a i cost fees coins spent F' o len q out →
        Leads p lib ⟨w 1, q, out⟩ post) :
    Leads p lib ⟨coreRV64StringDisposeBase, w, heap⟩ post := by
  have stack := site.stack
  have mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have below : w 2 - 4128#64 = r 2 - 7248#64 := by rw [w2, BitVec.sub_sub]; rfl
  have text : StringAt p H (w 10) 0 [] heap := by
    obtain ⟨one, two⟩ := state.texts
    rcases place with at_ | at_ <;> rw [at_]
    · exact (show r 2 - 496#64 + 8#64 = r 2 - 488#64 by bv_omega) ▸ one
    · exact (show r 2 - 496#64 + 40#64 = r 2 - 456#64 by bv_omega) ▸ two
  have call := leads_dispose (r := w) now.saved.host now.saved.blocks cover link
    (by rw [below]; region) (by rcases place with at_ | at_ <;> rw [at_] <;> region)
    (by rw [below]; exact taken_part mine (by region))
    (by rw [below]; rcases place with at_ | at_ <;> rw [at_] <;> region) text
  refine leads_handed call now.saved.host.keep ?_
  rw [List.nil_append, below]
  rintro q out top saved - step still
  have parts : ∀ z ∈ [(r 2 - 7248#64, 4128)], ∃ y ∈ connectScratch r, Part z y :=
    List.forall_mem_singleton.mpr (scratch_calls (by region))
  have copy : Copy heap out (txState r) (txState r) 72 :=
    keeps_copy step.keeps state.fresh.taken (List.forall_mem_singleton.mpr
      (show Apart _ (r 2 - 496#64, 72) by region))
  replace now := now.beside site.off step still (fun q mem => .inl (parts q mem)) (w := q)
    fun k mem => (kept_call top saved k mem).trans (kept k mem)
  exact k q out (top.trans w2) saved (state.copied copy
    (taken_part (now.memory.over.mine _ (.head _)) txState_part)) now

set_option maxRecDepth 65536 in
/-- The end of the state object after the check of the relative locks. -/
theorem runDrops (cover : lib.Covers (heapLibrary H)) (site : RunSite p lib r C K txs e rest b m)
    (state : EmptyState p H (txState r) heap)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2262#64, u, heap⟩ fun t =>
      t.pc = coreRV64ConnectBlockBase + 2296#64 ∧
        RunState V lib cell r C K F m a i cost fees coins spent F' o len t.regs t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2280#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 456#64 := by subst regs'; rv_fact
  have w18 : w 18 = 4096#64 := by subst regs'; rv_fact
  have regs : Keeps runKept w u := by
    subst regs'
    clear u2 u8 u9 u21 u24 u26 kept
    rv_keeps
  clear regs'
  refine textDrop cover site (by rw [w1]; decide) w2 (.inr w10) regs state now ?_
  clear state now u2 u8 u9 u21 u24 u26 kept code'
  intro q heap q2 saved state now
  have q18 : q 18 = 4096#64 := (saved 18 (by decide)).trans w18
  rw [w1]
  clear regs w1 w2 w10 w18 saved
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2296#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 488#64 := by subst regs'; rv_fact
  have regs : Keeps runKept w q := by
    subst regs'
    clear q2 q18
    rv_keeps
  clear regs'
  refine textDrop cover site (by rw [w1]; decide) w2 (.inl w10) regs state now ?_
  intro t out _ _ _ now
  exact .done ⟨w1, now⟩

end BtcLean.Impl.ISA.RV64.Chain
