import BtcLean.Impl.ISA.RV64.Chain.StringDispose
import BtcLean.Impl.ISA.RV64.Chain.StringOf
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `Desk`

  This type belongs to `Reject.lean`:
  the calls of a reject path in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The places that a reject path uses. The stack pointer is `sp`, the state is at
`st`, and the strings are at `a` and `b`. All of them lie in the ranges `R`, which
the caller expects to change. -/
structure Desk (p : Permissions) (H : Heap (Data p)) (R : List (Word × Nat)) (sp st a b : Word)
    (m1 : Memory) : Prop where
  /-- The stack for the called functions. -/
  stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272)
  /-- It is in use. -/
  stackTaken : H.Owned m1 (sp - 4272#64) 4272
  /-- It may change. -/
  stackIn : ∃ r ∈ R, Part (sp - 4272#64, 4272) r
  /-- The reason. -/
  one : Owned p.readable p.writable 8 (a, 32)
  /-- It is in use. -/
  oneTaken : H.Owned m1 a 32
  /-- It may change. -/
  oneIn : ∃ r ∈ R, Part (a, 32) r
  /-- The message. -/
  two : Owned p.readable p.writable 8 (b, 32)
  /-- It is in use. -/
  twoTaken : H.Owned m1 b 32
  /-- It may change. -/
  twoIn : ∃ r ∈ R, Part (b, 32) r
  /-- The state. -/
  state : Owned p.readable p.writable 8 (st, 72)
  /-- It is in use. -/
  stateTaken : H.Owned m1 st 72
  /-- It may change. -/
  stateIn : ∃ r ∈ R, Part (st, 72) r
  /-- The reason is not on the stack of the called functions. -/
  oneGap : Apart (sp - 4272#64, 4272) (a, 32)
  /-- Neither is the message. -/
  twoGap : Apart (sp - 4272#64, 4272) (b, 32)
  /-- Neither is the state. -/
  stateGap : Apart (sp - 4272#64, 4272) (st, 72)
  /-- The strings are apart. -/
  slots : Apart (a, 32) (b, 32)
  /-- The reason is apart from the state. -/
  stateOne : Apart (st, 72) (a, 32)
  /-- The message is apart from the state. -/
  stateTwo : Apart (st, 72) (b, 32)

end BtcLean.Impl.ISA.RV64.Chain
