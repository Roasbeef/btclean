import BtcLean.Impl.ISA.RV64.Chain.BlockContextCode
import BtcLean.Impl.ISA.RV64.Chain.BlockContextRoom
import BtcLean.Impl.ISA.RV64.Chain.Go.StockTactic
import BtcLean.Impl.ISA.RV64.Chain.SanityState
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The state of btcd's checkBlockContext on RV64

  The structure says what holds between two parts of the function. The tactic
  `context_state` proves it.

  Checked claims:
  * `BlockContextState.cheaper`: the state is the same if less of the heap is left.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The caches of the
transactions have the new objects `more`. The answers about soft forks are in the view `D`. At
the start they were in the ranges `old`. The heap still has room for `e` bytes. -/
structure BlockContextState (G : Program) (S : Given) (D : DeploymentView)
    (old : List (Word × Nat)) (c : SanityCall) (more : List (Word × Nat)) (e : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S c.A c.sp (max D.deep (G.deep + 808))
    [(c.sp, 208), (c.sp + 216#64, 32), (c.r 10 + 240#64, 16)]
    [(c.sp, 208), (c.sp + 216#64, 32), (c.r 10 + 240#64, 16)] [] e heap
  /-- The caches of the transactions and the answers. -/
  stock : Stock D G S c.A c.sp [(c.sp, 208), (c.sp + 216#64, 32), (c.r 10 + 240#64, 16)] old
    c.bs c.txs c.hs more heap
  /-- The functions are loaded. -/
  code : BlockContextCode G heap
  /-- The stack pointer. -/
  top : q 2 = c.sp
  /-- The register of the goroutine. -/
  thread : q 27 = G.thread
  /-- The return address is in the frame. -/
  link : readLE heap c.sp 8 = c.r 1
  /-- The chain. -/
  chain : readLE heap (c.sp + 216#64) 8 = c.r 10
  /-- The block. -/
  self : readLE heap (c.sp + 224#64) 8 = c.r 11
  /-- The last block of the chain. -/
  node : readLE heap (c.sp + 232#64) 8 = c.r 12
  /-- The message of the block. -/
  msg : readLE heap (c.sp + 104#64) 8 = S.data (c.r 11)

/-- Less of the heap is left. -/
theorem BlockContextState.cheaper {G : Program} {S : Given} {D : DeploymentView}
    {old : List (Word × Nat)} {c : SanityCall} {more : List (Word × Nat)} {e e' : Nat}
    {q : Nat → Word} {heap : Memory} (h : BlockContextState G S D old c more e q heap)
    (le : e' ≤ e) : BlockContextState G S D old c more e' q heap :=
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  { h with now := h.now.less refl refl refl le_rfl (by omega) }

/-- Prove the caches and the answers behind a stretch of code. -/
macro (name := contextStockTactic) "context_stock" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine Stock.stores (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ <;>
       region))

/-- Prove that the state is that of the function between two parts. -/
macro (name := contextStateTactic) "context_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by context_stock, by sanity_code,
    by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩)

end BtcLean.Impl.ISA.RV64.Chain
