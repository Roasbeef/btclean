import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWitnessRV64
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The state of btcd's ExtractWitnessCommitment on RV64

  The function walks over the outputs of a transaction. Its frame has 56 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The frame starts at `sp`,
the transaction is at `tx`, and the function returns to `back`. -/
structure WitnessScan (G : Program) (S : Given) (A : Activation) (sp tx back : Word)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S A sp G.deep [(sp, 56), (sp + 64#64, 8)] [(sp, 56), (sp + 64#64, 8)] [] 0 heap
  /-- The jumps between distant functions are loaded. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The function is loaded. -/
  code : Linked G.p BtcdWitnessRV64.image heap
  /-- The stack pointer. -/
  top : q 2 = sp
  /-- The register of the goroutine. -/
  thread : q 27 = G.thread
  /-- The return address is in the frame. -/
  link : readLE heap sp 8 = back
  /-- The frame has the address of the transaction. -/
  self : readLE heap (sp + 48#64) 8 = tx

/-- Prove that the state is that of the function between two parts. -/
macro (name := scanStateTactic) "scan_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by with_reducible assumption, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩)

end BtcLean.Impl.ISA.RV64.Chain
