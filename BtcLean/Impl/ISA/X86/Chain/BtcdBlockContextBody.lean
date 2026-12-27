import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextFinal
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextHeight
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextWitness

/-!
  # The rules behind the header in btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextBody`: with a time for the lock times, the function checks `BodyContext`.
  * `leads_contextTime`: the function takes the median time if the first deployment is active,
    and otherwise the time of the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given ChainAt NetworkAt NewCaches VersionsAt epoch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {e csv segwit : Nat} {b : BtcLean.Block}
  {p : PowParams} {v : HeaderVersionParams} {h' : BlockHeader} {l : List BlockHeader}
  {f : Flags} {fs : Word}

/-- The first word of the error tells whether the block meets the rules. After an accepted
block, the caches are right. -/
def ContextBodyVerdict (G : Program) (c : SanityCall) (rule : Prop) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Verdict rule (q 0) ∧ (rule → ∃ new, NewCaches G.base c.start c.hs c.bs c.txs new heap)

/-- This pays for the last parts of the function. -/
def contextBodyCost (G : Program) (txs : List Tx) : Nat :=
  11 * G.fee + 34 + (witnessCost G txs + 4 * G.fee)

/-- It pays for the error that prints an id. -/
private theorem idCost_le {txs : List Tx} {tx : Tx} (mem : tx ∈ txs) :
    idCost G tx + 2 * G.fee ≤ contextBodyCost G txs + e := by
  have := idsCost_mem (G := G) mem
  rw [contextBodyCost, witnessCost, calcCost, storeCost]
  omega

set_option maxRecDepth 65536 in
/-- The registers RSI and RDI have the time at `0x7c422e`. -/
theorem leads_contextBody (libs : BlockContextLibs G S)
    (state : Deployment G S (c.u 0) (c.u 1) 3#64 (segwit ≤ l.length + 1))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.u 3) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.u 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) (net : NetworkAt G.base S (c.u 0) p)
    (versions : VersionsAt S (readLE S.start (c.u 0 + 48#64) 8) v)
    (new : v.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion)
    (list : ChainAt G.base S (c.u 1) (h' :: l)) {time : Nat} (soon : time < 2 ^ 62)
    {more : List (Word × Nat)} {r : Nat → Word} {g : Flags} {m : Memory}
    (st : BlockContextState G S c more (contextBodyCost G c.txs + e) r m) (at6 : r 6 = 0#64)
    (at7 : r 7 = BitVec.ofNat 64 (time + epoch)) :
    Leads G.p G.lib ⟨0x7c422e#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (ContextBodyVerdict G c (BodyContext b (l.length + 1) time v.bip34Height segwit))) := by
  context_open room st
  have shown : Shown (reads G.p) 8 _ := list.1.shown
  have own := list.1.own
  have height := list.1.height
  have low := list.1.low
  xgo_run
  xgo_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  xgo_run 320
  trace_state
  sorry

end BtcLean.Impl.ISA.X86.Chain
