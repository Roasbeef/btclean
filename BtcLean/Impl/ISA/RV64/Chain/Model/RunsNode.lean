import BtcLean.Impl.ISA.RV64.Chain.BtcdInitNode
import BtcLean.Impl.ISA.RV64.Chain.Model.Nodes
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsHeader

/-!
  # btcd's initBlockNode runs in the simple program

  The program may write the new node, so it lies behind the inputs.

  Checked claims:
  * `runs_initNode`: initBlockNode returns for each header and each chain with
    up to 4000 blocks. So its theorem says something.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Go Wide

/-- initBlockNode returns in this program. X11 has the header and X12 the chain
of the parent. -/
theorem runs_initNode (h : BlockHeader) (l : List BlockHeader) (few : l.length ≤ 4000) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      HeaderAt G S (r 11) h ∧ ChainAt G S (r 12) l ∧
      Leads G.p G.lib ⟨btcdRV64InitNodeBase, r, m⟩
        (Returned G ⟨btcdRV64InitNodeBase, r, m⟩ [(r 2 + 8#64, 24), (r 10, 120)] (10 * G.fee)
          fun _ heap => NewNode G S m heap (r 10) (r 12) l h) := by
  have many : l.length ≤ 4096 := by omega
  have size : (chainBytes 0x0f001000 l ++ headerBytes (0x0f001000 + 256 * l.length) h).length =
      256 * l.length + 128 := by
    rw [List.length_append, chainBytes_length many, headerBytes_length]
  obtain ⟨S, r, m, args, call⟩ := exists_call
    (chainBytes 0x0f001000 l ++ headerBytes (0x0f001000 + 256 * l.length) h) (by omega)
    (fun k => if k = 10 then BitVec.ofNat 64 (0x0f001000 + (256 * l.length + 128)) else
      if k = 11 then BitVec.ofNat 64 (0x0f001000 + 256 * l.length) else
        BitVec.ofNat 64 (tip 0x0f001000 l))
    (spill := 24) (depth := 128 + 72 + 256) (calls := 10) (by decide) (by decide) (by decide)
  have r10 := args 10 (by decide) (by decide) (by decide)
  have r11 := args 11 (by decide) (by decide) (by decide)
  have r12 := args 12 (by decide) (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at r10 r11 r12
  have chain := call.holds.left.chain (serve := fun pc => (table.lookup pc).getD id) (by decide)
    (by decide) many
  have head := call.holds.right
  have ready := call.behind 120 (by decide)
  have obj := call.words (by rw [size]; omega) 120 (by decide)
  rw [chainBytes_length many] at head
  rw [size, ← r10] at ready obj
  have head := head.header (by omega)
  rw [← r11] at head
  rw [← r12] at chain
  refine ⟨simple, S, r, m, head, chain, leads_initNode simple_runtime simple_bigLibrary
    simple_bigArithmetic simple_hashLibrary call.jumps call.work call.header call.types
    call.globals ready call.spill obj head chain (by omega)⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
