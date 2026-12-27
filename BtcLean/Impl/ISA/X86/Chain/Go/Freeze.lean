import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # Objects that a Go function on x86-64 does not change for a while

  The statements about memory are those of the RV64 files.

  Checked claims:
  * `Ready.keep`: a function can start with more inputs.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Lasting)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l K : List (Word × Nat)}
  {depth cost : Nat}

/-- A function can start with more inputs. -/
theorem Ready.keep (h : Ready G S r m rs l depth cost) (last : ∀ s ∈ K, Lasting G.base m s)
    (away : ∀ s ∈ rs, Away s K) : Ready G (S.keep m K) r m rs l depth cost :=
  { h with
    world := h.world.keep last
    stack := h.stack.keep h.world
    able := fun s mem => (h.able s mem).keep (away s mem) }

end BtcLean.Impl.ISA.X86.Go
