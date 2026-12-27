import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.FieldWords
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderWords
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # btcd's header of a block node on RV64

  A node has the fields of its header but not the hash of the previous block. The
  function `Header` takes it from the node of the parent and puts the header on the
  stack of its caller.

  Checked claims:
  * `leads_nodeHeader`: the result is the header of the block if it names its parent.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h y : BlockHeader}
  {l : List BlockHeader}

set_option maxRecDepth 65536 in
/-- `Header` returns the header of the node at X10. The hash of the previous block is the
one of the parent node. -/
theorem leads_nodeHeader (code : Linked G.p BtcdDeploymentRV64.image m) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 2 + 8#64, 112)] [] (G.deep + 16) 0)
    (place : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 112))
    (chain : ChainAt G S (r 10) (h :: y :: l)) :
    Leads G.p G.lib ⟨btcdRV64NodeHeaderBase, r, m⟩
      (Returned G ⟨btcdRV64NodeHeaderBase, r, m⟩ [(r 2 + 8#64, 112)] 0 fun _ heap =>
        HeaderWords heap (r 2 + 8#64) { h with prevBlockHash := y.hash }) := by
  have shown := chain.1.shown
  have own := chain.1.own
  have version := chain.1.version
  have bits := chain.1.bits
  have nonce := chain.1.nonce
  have time := chain.1.time
  have shown₁ := chain.2.1.1.shown
  have own₁ := chain.2.1.1.own
  have shown₂ := globals.zone_shown
  have own₂ := globals.zone_own
  have zone := globals.zone
  go_start 16
  go_run
  rw [ite_eq_right chain.2.1.1.some]
  go_run 150
  go_copy heap
  have previous : Symbolic.Bytes heap (r 2 + 12#64) y.hash.bytes := by
    refine Bytes.copy ?_ y.hash.2.le copy
    exact chain.2.1.1.hash.bytes (now.stores (by region)).world.still
  clear copy
  go_run 230
  go_copy heap
  have root : Symbolic.Bytes heap (r 2 + 44#64) h.merkleRoot.bytes := by
    refine Bytes.copy ?_ h.merkleRoot.2.le copy
    exact chain.1.root.bytes (now.stores (by region)).world.still
  replace previous : Symbolic.Bytes heap (r 2 + 12#64) y.hash.bytes :=
    previous.same y.hash.2 (by region)
  clear copy
  go_run
  go_return
  constructor
  all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
  · exact signed_word h.version
  · exact previous.same y.hash.2 (by region)
  · exact root.same h.merkleRoot.2 (by region)
  · exact (BitVec.ofNat_add _ _).symm
  · exact word_word h.bits
  · exact word_word h.nonce

end BtcLean.Impl.ISA.RV64.Chain
