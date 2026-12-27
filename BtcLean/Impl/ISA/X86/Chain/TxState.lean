import BtcLean.Impl.ISA.BlockImages.BtcdSanityAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The parts of btcd's transaction check on x86-64

  CheckTransactionSanity is proved in parts. They pass on the state of the
  frame, which this structure describes. The tactic `xtx_state` proves it behind
  a stretch of code, and `xtx_fact` proves what a register or the frame holds.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the check between two of its parts. The function was entered with
the registers `r` and the memory `m`. RAX had the address of the btcutil.Tx, whose
message is at `tx`. The heap still has room for `e` bytes. -/
structure TxState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (cost : Nat) (tx : Word)
    (e : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], cost, m⟩ (r 4 + 18446744073709551024#64) G.deep
    [(r 4 + 18446744073709551024#64, 592), (r 4 + 8#64, 8)]
    [(r 4 + 18446744073709551024#64, 592), (r 4 + 8#64, 8), (r 4, 8)] [] e heap
  /-- The function is loaded. -/
  code : Linked G.p BtcdSanityAMD64.image heap
  /-- The registers and the saved words. -/
  mid : Midway G 584 r m q heap
  /-- The frame has the address of the message. -/
  own : readLE heap (r 4 + 18446744073709551416#64) 8 = tx
  /-- The caller's slot has the argument. -/
  arg : readLE heap (r 4 + 8#64) 8 = r 0

/-- Prove what a register or a place in the frame holds. -/
macro (name := xtxFactTactic) "xtx_fact" : tactic => `(tactic| first
  | with_reducible assumption
  | (simp only [readMemory]; done)
  | (simp only [↓readPut, readKnown, BitVec.ofNat_add]; done)
  | (simp only [↓readPut, readKnown]; with_reducible assumption))

/-- Prove that the state is that of the check between two parts. -/
macro (name := xtxStateTactic) "xtx_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by xgo_midway, by xtx_fact, by xtx_fact⟩)

end BtcLean.Impl.ISA.X86.Chain
