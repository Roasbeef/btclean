import BtcLean.Impl.ISA.X86.Chain.Go.BoxTactic
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.SanityCode
import BtcLean.Impl.ISA.X86.Chain.SanityRoom
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The parts of btcd's checkBlockSanity on x86-64

  The function is proved in parts. They pass on the state of the frame, which
  this structure describes.

  * `sanity_open` names the facts about the state.
  * `xsanity_state` proves the state behind a stretch of code.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function between two of its parts. The caches of the
transactions have the new objects `more`. The heap still has room for `e` bytes. -/
structure SanityState (G : Program) (S : Given) (c : SanityCall) (more : List (Word × Nat))
    (e : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S c.A (c.u 4 + 18446744073709551032#64) (G.deep + 592) (sanityRanges (c.u 4))
    ((c.u 4, 8) :: sanityRanges (c.u 4)) [] e heap
  /-- The caches of the transactions. -/
  boxes : Boxes G.base S c.A (c.u 4 + 18446744073709551032#64) (sanityRanges (c.u 4)) c.bs c.txs
    c.hs more heap
  /-- The functions are loaded. -/
  code : SanityCode G heap
  /-- The registers and the saved words. -/
  mid : Midway G 576 c.u c.start q heap
  /-- The first argument is in its place. -/
  self : readLE heap (c.u 4 + 8#64) 8 = c.u 0
  /-- The frame has the address of the message. -/
  msg : readLE heap (c.u 4 + 18446744073709551448#64) 8 = S.data (c.u 0)

/-- Name the facts about the storage and the state of the function. -/
macro (name := sanityOpenTactic) "sanity_open " room:ident st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (have $(id `frame) := ($room).frame
     have $(id `args) := ($room).args
     have $(id `below) := ($room).below
     have $(id `top) := ($room).top
     have $(id `link) := ($room).link
     have $(id `thread) := ($room).thread
     have ⟨$(id `low_zero), $(id `high_zero)⟩ := ($room).zero
     have $(id `cells) := ($room).cells_away
     obtain ⟨$(id `now), $(id `boxes), ⟨$(id `code), $(id `sizes), $(id `merkle), $(id `sigOps),
       $(id `header), $(id `work), $(id `time)⟩, ⟨$(id `top_now), $(id `base_now),
       $(id `thread_now), $(id `low_now), $(id `high_now), $(id `forward_now), $(id `back),
       $(id `saved)⟩, $(id `self), $(id `msg_)⟩ := $st
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Prove the state of the caches behind a stretch of code. -/
macro (name := sanityBoxesTactic) "xsanity_boxes" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine RV64.Go.Boxes.stores (by with_reducible assumption)
       (RV64.Go.Now.able (by with_reducible assumption)) ?_ ?_ <;> region))

/-- Prove that the functions are still loaded. -/
macro (name := sanityCodeTactic) "xsanity_code" : tactic => `(tactic| first
  | with_reducible assumption
  | (constructor <;> with_reducible assumption))

/-- Prove that the state is that of the function between two parts. -/
macro (name := sanityStateTactic) "xsanity_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by xsanity_boxes, by xsanity_code,
    by xgo_midway, by xtx_fact, by xtx_fact⟩)

end BtcLean.Impl.ISA.X86.Chain
