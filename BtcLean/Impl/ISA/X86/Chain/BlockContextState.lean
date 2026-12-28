import BtcLean.Impl.ISA.X86.Chain.BlockContextCode
import BtcLean.Impl.ISA.X86.Chain.BlockContextRoom
import BtcLean.Impl.ISA.X86.Chain.Go.StockTactic
import BtcLean.Impl.ISA.X86.Chain.SanityState

/-!
  # The state of btcd's checkBlockContext on x86-64

  The structure says what holds between two parts of the function. The tactic
  `context_open` names its facts, `xcontext_stock` proves the caches and the answers, and
  `xcontext_state` proves the whole state.

  Checked claims:
  * `BlockContextState.cheaper`: the state is the same if less of the heap is left.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (DeploymentView Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The caches of the
transactions have the new objects `more`. The answers about soft forks are in the view `D`. At
the start they were in the ranges `old`. The heap still has room for `e` bytes. -/
structure BlockContextState (G : Program) (S : Given) (D : DeploymentView)
    (old : List (Word × Nat)) (c : SanityCall) (more : List (Word × Nat)) (e : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S c.A (c.u 4 + 18446744073709551400#64) (max D.deep (G.deep + 832))
    (contextRanges (c.u 4) (c.u 0)) ((c.u 4, 8) :: contextRanges (c.u 4) (c.u 0)) [] e heap
  /-- The caches of the transactions and the answers. -/
  stock : Stock D G.base S c.A (c.u 4 + 18446744073709551400#64) (c.u 4, 8)
    (contextRanges (c.u 4) (c.u 0)) old c.bs c.txs c.hs more heap
  /-- The functions are loaded. -/
  code : BlockContextCode G heap
  /-- The registers and the saved words. -/
  mid : Midway G 208 c.u c.start q heap
  /-- The chain. -/
  chain : readLE heap (c.u 4 + 8#64) 8 = c.u 0
  /-- The block. -/
  self : readLE heap (c.u 4 + 16#64) 8 = c.u 3
  /-- The last block of the chain. -/
  node : readLE heap (c.u 4 + 24#64) 8 = c.u 1
  /-- The message of the block. -/
  msg : readLE heap (c.u 4 + 18446744073709551504#64) 8 = S.data (c.u 3)

/-- Less of the heap is left. -/
theorem BlockContextState.cheaper {G : Program} {S : Given} {D : DeploymentView}
    {old : List (Word × Nat)} {c : SanityCall} {more : List (Word × Nat)} {e e' : Nat}
    {q : Nat → Word} {heap : Memory} (h : BlockContextState G S D old c more e q heap)
    (le : e' ≤ e) : BlockContextState G S D old c more e' q heap :=
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  { h with now := h.now.less refl refl refl le_rfl (by omega) }

/-- Name the facts about the storage and the state of the function. -/
macro (name := contextOpenTactic) "context_open " room:ident st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (have $(id `frame) := ($room).frame
     have $(id `args) := ($room).args
     have $(id `apart) := ($room).apart
     have $(id `apart') := ($room).apart'
     have $(id `apart'') := ($room).apart''
     have $(id `below) := ($room).below
     have $(id `top) := ($room).top
     have $(id `link) := ($room).link
     have $(id `thread) := ($room).thread
     have ⟨$(id `low_zero), $(id `high_zero)⟩ := ($room).zero
     have $(id `cells) := ($room).cells_away
     obtain ⟨$(id `now), $(id `stock), ⟨$(id `work), $(id `header), $(id `context), $(id `points),
       $(id `time_), $(id `code), $(id `witness), $(id `merkle), $(id `sizes)⟩,
       ⟨$(id `top_now), $(id `base_now), $(id `thread_now), $(id `low_now), $(id `high_now),
       $(id `forward_now), $(id `back), $(id `saved)⟩, $(id `chain), $(id `self), $(id `node),
       $(id `msg)⟩ := $st
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Prove the caches and the answers behind a stretch of code. -/
macro (name := contextStockTactic) "xcontext_stock" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine Stock.stores (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ <;>
       region))

/-- Prove that the state is that of the function between two parts. -/
macro (name := contextStateTactic) "xcontext_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by xcontext_stock, by xsanity_code,
    by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩)

end BtcLean.Impl.ISA.X86.Chain
