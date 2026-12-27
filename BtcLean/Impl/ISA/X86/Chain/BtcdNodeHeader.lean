import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.HashWords
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderWords
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf

/-!
  # The header of a block node in btcd on x86-64

  `blockNode.Header` writes the header of the block that a node describes. A node does not
  keep the hash of the previous block, so the function reads it from the parent node.

  Checked claims:
  * `leads_nodeHeader`: the result is the header of the node, with the hash of its parent.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h y : BlockHeader}
  {l : List BlockHeader} {f : Flags} {fs : Word}

private theorem word_word (x : UInt32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 x.toNat)) >>> 0)) = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ushiftRight_zero, narrow_wide, narrow_ofNat, wide_small x.toNat_lt]

set_option maxRecDepth 65536 in
/-- `Header` returns the header of the node at RAX. The hash of the previous block is the
one of the parent node. -/
theorem leads_nodeHeader (code : Linked G.p BtcdDeploymentAMD64.image m)
    (globals : BtcdGlobals G S) (ready : Ready G S r m [(r 4 + 8#64, 112)] [] 0 0)
    (place : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 112))
    (chain : ChainAt G.base S (r 0) (h :: y :: l)) :
    Leads G.p G.lib ⟨btcdAMD64NodeHeaderBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeHeaderBase, r, f, m, fs⟩ [(r 4 + 8#64, 112)] 0 fun _ heap =>
        HeaderWords heap (r 4 + 8#64) { h with prevBlockHash := y.hash }) := by
  have shown : Shown (reads G.p) 8 (r 0, 120) := chain.1.shown
  have own := chain.1.own
  have version := chain.1.version
  have bits := chain.1.bits
  have nonce := chain.1.nonce
  have time := chain.1.time
  have shown₁ : Shown (reads G.p) 8 (readLE S.start (r 0) 8, 120) := chain.2.1.1.shown
  have own₁ := chain.2.1.1.own
  have shown₂ : Shown (reads G.p) 8 (0xf97060#64, 8) := globals.zone_shown
  have own₂ := globals.zone_own
  have zone := globals.zone
  xgo_leaf
  have skirts := now.skirts
  xgo_run
  rw [ite_eq_right chain.2.1.1.some]
  xgo_run
  have previous : Symbolic.Bytes S.start (readLE S.start (r 0) 8 + 16#64) y.hash.bytes :=
    chain.2.1.1.hash.bytes (fun _ _ => rfl)
  have root : Symbolic.Bytes S.start (r 0 + 80#64) h.merkleRoot.bytes :=
    chain.1.root.bytes (fun _ _ => rfl)
  xgo_return
  constructor
  all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
  · exact word_word h.version
  · xgo_hash previous with y.hash.2
  · xgo_hash root with h.merkleRoot.2
  · exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add _ _).symm
  · exact word_word h.bits
  · exact word_word h.nonce

end BtcLean.Impl.ISA.X86.Chain
