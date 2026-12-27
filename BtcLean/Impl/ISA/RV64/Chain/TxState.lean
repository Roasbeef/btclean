import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The parts of btcd's transaction check on RV64

  CheckTransactionSanity is proved in parts. They pass on the state of the
  frame, which this structure describes. The tactic `tx_state` proves it behind
  a stretch of code, and `tx_fact` proves what a register or the frame holds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the check between two of its parts. The frame starts at `sp`. The
function checks the btcutil.Tx at `self`, whose message is at `tx`. It returns
to `back`. The heap still has room for `e` bytes. -/
structure TxState (G : Program) (S : Given) (A : Activation) (sp tx self back : Word) (e : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S A sp G.deep [(sp, 584), (sp + 592#64, 8)] [(sp, 584), (sp + 592#64, 8)] [] e heap
  /-- The jumps between distant functions are loaded. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The function is loaded. -/
  code : Linked G.p BtcdSanityRV64.image heap
  /-- The stack pointer. -/
  top : q 2 = sp
  /-- The register of the goroutine. -/
  thread : q 27 = G.thread
  /-- The return address is in the frame. -/
  link : readLE heap sp 8 = back
  /-- The frame has the address of the message. -/
  own : readLE heap (sp + 392#64) 8 = tx
  /-- The caller's slot has the argument. -/
  arg : readLE heap (sp + 592#64) 8 = self

/-- Prove what a register or a place in the frame holds. -/
macro (name := txFactTactic) "tx_fact" : tactic => `(tactic| first
  | with_reducible assumption
  | (simp only [readMemory]; done)
  | (simp only [↓readPut, BitVec.ofNat_add]; done)
  | (simp only [↓readPut]; with_reducible assumption))

/-- Prove that the state is that of the check between two parts. -/
macro (name := txStateTactic) "tx_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by with_reducible assumption, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩)

end BtcLean.Impl.ISA.RV64.Chain
