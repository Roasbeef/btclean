import BtcLean.Impl.ISA.RV64.Chain.Go.BoxTactic
import BtcLean.Impl.ISA.RV64.Chain.SanityCode
import BtcLean.Impl.ISA.RV64.Chain.SanityRoom
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The parts of btcd's checkBlockSanity on RV64

  The function is proved in parts. They pass on the state of the frame, which
  this structure describes. The tactic `sanity_state` proves it behind a
  stretch of code.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The caches of the
transactions have the new objects `more`. The heap still has room for `e` bytes. -/
structure SanityState (G : Program) (S : Given) (c : SanityCall) (more : List (Word × Nat))
    (e : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S c.A c.sp (G.deep + 584) [(c.sp, 576), (c.sp + 584#64, 40)]
    [(c.sp, 576), (c.sp + 584#64, 40)] [] e heap
  /-- The caches of the transactions. -/
  boxes : Boxes G S c.A c.sp [(c.sp, 576), (c.sp + 584#64, 40)] c.bs c.txs c.hs more heap
  /-- The functions are loaded. -/
  code : SanityCode G heap
  /-- The stack pointer. -/
  top : q 2 = c.sp
  /-- The register of the goroutine. -/
  thread : q 27 = G.thread
  /-- The return address is in the frame. -/
  link : readLE heap c.sp 8 = c.r 1
  /-- The first argument is in its place. -/
  self : readLE heap (c.sp + 584#64) 8 = c.r 10
  /-- The frame has the address of the message. -/
  msg : readLE heap (c.sp + 416#64) 8 = S.data (c.r 10)

/-- Writes to the frame keep the caches. -/
theorem boxes_stores {G : Program} {S : Given} {A : Activation} {sp : Word}
    {w l n hs more : List (Word × Nat)} {bs : List Word} {txs : List Tx} {depth k : Nat}
    {m m' : Memory} (boxes : Boxes G S A sp l bs txs hs more m)
    (now : Now G S A sp depth w l n k m) (stores : Changes w m m') (sub : Covered w l) :
    Boxes G S A sp l bs txs hs more m' := boxes.stores now.able sub stores

/-- Prove the state of the caches behind a stretch of code. -/
macro (name := sanityBoxesTactic) "sanity_boxes" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine boxes_stores (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ <;>
       region))

/-- Prove that the functions are still loaded. -/
macro (name := sanityCodeTactic) "sanity_code" : tactic => `(tactic| first
  | with_reducible assumption
  | (constructor <;> with_reducible assumption))

/-- Prove that the state is that of the function between two parts. -/
macro (name := sanityStateTactic) "sanity_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by sanity_boxes, by sanity_code,
    by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩)

end BtcLean.Impl.ISA.RV64.Chain
