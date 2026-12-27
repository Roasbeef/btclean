import BtcLean.Impl.ISA.X86.Chain.Go.ListAt
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # Two new lists of block nodes on x86-64

  btcd's getReorganizeNodes returns two lists that it has created. No other
  object overlaps them.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Fresh elements)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The lists at `D` and `L` did not exist in the memory `m`. In `heap` they have
the elements `ds` and `ls` with the nodes `vs` and `ws`. -/
structure NewLists (G : Program) (m heap : Memory) (D L : Word) (ds ls vs ws : List Word) :
    Prop where
  /-- The first list. -/
  one : ListAt heap D ds vs
  /-- The second list. -/
  two : ListAt heap L ls ws
  /-- Their storage is new. -/
  fresh : ∀ s ∈ (D, 48) :: elements ds ++ (L, 48) :: elements ls, Fresh G.base m heap [] s
  /-- The program may write it. -/
  owned : ∀ s ∈ (D, 48) :: elements ds ++ (L, 48) :: elements ls,
    Owned (reads G.p) (writes G.p) 8 s
  /-- The lists do not overlap. -/
  away : ∀ s ∈ (D, 48) :: elements ds, Away s ((L, 48) :: elements ls)

end BtcLean.Impl.ISA.X86.Go
