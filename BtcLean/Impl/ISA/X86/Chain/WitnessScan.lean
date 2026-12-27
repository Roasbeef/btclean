import BtcLean.Impl.ISA.BlockImages.BtcdWitnessAMD64
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The state of btcd's ExtractWitnessCommitment on x86-64

  The function walks over the outputs of a transaction. Its frame has 56 bytes with the
  return address of the next callee.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The function was entered with
the registers `u` and the memory `start`. The transaction is at `tx`. -/
structure WitnessScan (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (cost : Nat)
    (tx : Word) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, [(u 4 + 8#64, 8)], cost, start⟩ (u 4 + 18446744073709551560#64) G.deep
    [(u 4 + 18446744073709551560#64, 56), (u 4 + 8#64, 8)]
    [(u 4 + 18446744073709551560#64, 56), (u 4 + 8#64, 8), (u 4, 8)] [] 0 heap
  /-- The function is loaded. -/
  code : Linked G.p BtcdWitnessAMD64.image heap
  /-- The registers and the saved words. -/
  mid : Midway G 48 u start q heap
  /-- The frame has the address of the transaction. -/
  self : readLE heap (u 4 + 18446744073709551600#64) 8 = tx

/-- Prove that the state is that of the function between two parts. -/
macro (name := scanStateTactic) "xscan_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by xgo_midway, by xtx_fact⟩)

end BtcLean.Impl.ISA.X86.Chain
