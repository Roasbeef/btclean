import BtcLean.Impl.ISA.X86.Chain.AcceptSlots
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The state of maybeAcceptBlockHeader before it changes the index on x86-64

  The first part of the function looks up the parent and checks the header. The
  maps of the index and the view of the header chain are inputs of this part.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges of the caller that the first part of the function writes. -/
abbrev acceptWrites (u : Nat → Word) (i v : Word) : List (Word × Nat) :=
  [(u 4 + 8#64, 24), (u 0 + 240#64, 16), (i + 40#64, 4), (v, 4)]

/-- The function has started with the registers `u` and the memory `m`. The
parent has the node `p`, and the new block has the node `a`. The rest of this
part may cost `e`. -/
structure AcceptState (G : Program) (S : Given) (u : Nat → Word) (m : Memory) (i v p a : Word)
    (cost e : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The frame, the saved registers and the return address. -/
  mid : Midway G 248 u m q heap
  /-- The function is running. -/
  now : Now G.base S ⟨u 4, acceptWrites u i v, cost, m⟩ (u 4 + 18446744073709551360#64)
    (G.deep + 816) ((u 4 + 18446744073709551360#64, 256) :: acceptWrites u i v)
    ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: acceptWrites u i v) [] e heap
  /-- The local variables. -/
  slots : AcceptSlots u p a heap
  /-- The lock of the index is free. -/
  free : readLE heap (i + 40#64) 4 = 0#64
  /-- The lock of the view is free. -/
  free' : readLE heap v 4 = 0#64

end BtcLean.Impl.ISA.X86.Chain
