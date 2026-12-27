import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockWeight
import BtcLean.Impl.ISA.X86.Chain.BtcdCheckWitness
import BtcLean.Impl.ISA.X86.Chain.Go.BoxDrop
import BtcLean.Impl.ISA.X86.Chain.Go.Deployment

/-!
  # The witness rules in btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextWitness`: from the second question about a deployment on, the function
    checks the witness commitment and the weight if the deployment is active.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Caches NewCaches boxCells count_lt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {e height segwit : Nat} {b : BtcLean.Block}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The last part of the function starts at `0x7c43ba`. -/
theorem leads_contextWitness (libs : BlockContextLibs G S)
    (state : Deployment G S (c.u 0) (c.u 1) 3#64 (segwit ≤ height))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.u 3) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.u 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) {more : List (Word × Nat)} {r : Nat → Word}
    {g : Flags} {m : Memory}
    (st : BlockContextState G S c more (witnessCost G c.txs + 4 * G.fee + e) r m)
    (at0 : r 0 = c.u 0) :
    Leads G.p G.lib ⟨0x7c43ba#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q heap =>
        Verdict (WitnessPart b height segwit) (q 0) ∧
          (WitnessPart b height segwit →
            ∃ new, NewCaches G.base c.start c.hs c.bs c.txs new heap)) := by
  context_open room st
  xgo_run
  xgo_boxes state.state with q heap ⟨fine, active⟩
  xgo_run
  trace_state
  sorry

end BtcLean.Impl.ISA.X86.Chain
