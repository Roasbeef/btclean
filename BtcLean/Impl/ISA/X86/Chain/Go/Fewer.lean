import BtcLean.Impl.ISA.RV64.Chain.Go.Fewer
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # A function that reads a part of a range on x86-64

  Checked claims:
  * `Ready.smaller`: the ranges to read can become smaller.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l l' : List (Word × Nat)}
  {depth cost : Nat}

/-- A function that reads less can start too. -/
theorem Ready.smaller (h : Ready G S r m rs l depth cost) (part : Covered l' l) :
    Ready G S r m rs l' depth cost :=
  { h with
    shown := fun s mem => by obtain ⟨q, one, sub⟩ := part s mem; exact (h.shown q one).part sub
    separate := h.separate.smaller part }

end BtcLean.Impl.ISA.X86.Go
