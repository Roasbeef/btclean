import BtcLean.Impl.ISA.RV64.Chain.Go.BoxTactic
import BtcLean.Impl.ISA.RV64.Chain.SanityCall
import BtcLean.Impl.ISA.RV64.Chain.SanityState
import BtcLean.Impl.ISA.RV64.Chain.TxState
import BtcLean.Impl.ISA.RV64.Chain.WitnessCode
import BtcLean.Impl.ISA.RV64.Chain.WitnessRoom

/-!
  # The state of btcd's ValidateWitnessCommitment on RV64

  The structure says what holds between two parts of the function. The tactic
  `witness_state` proves it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The caches of the
transactions have the new objects `more`. The heap still has room for `e` bytes. -/
structure WitnessState (G : Program) (S : Given) (c : SanityCall) (more : List (Word × Nat))
    (e : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S c.A c.sp (G.deep + 504) [(c.sp, 304), (c.sp + 312#64, 8)]
    [(c.sp, 304), (c.sp + 312#64, 8)] [] e heap
  /-- The caches of the transactions. -/
  boxes : Boxes G S c.A c.sp [(c.sp, 304), (c.sp + 312#64, 8)] c.bs c.txs c.hs more heap
  /-- The functions are loaded. -/
  code : WitnessCode G heap
  /-- The stack pointer. -/
  top : q 2 = c.sp
  /-- The register of the goroutine. -/
  thread : q 27 = G.thread
  /-- The return address is in the frame. -/
  link : readLE heap c.sp 8 = c.r 1
  /-- The argument is in its place. -/
  self : readLE heap (c.sp + 312#64) 8 = c.r 10

/-- Prove that the state is that of the function between two parts. -/
macro (name := witnessStateTactic) "witness_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by sanity_boxes, by sanity_code,
    by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩)

end BtcLean.Impl.ISA.RV64.Chain
