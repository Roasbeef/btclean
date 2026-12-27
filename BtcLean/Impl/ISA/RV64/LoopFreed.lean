import BtcLean.Impl.ISA.LoopHeadless
import BtcLean.Impl.ISA.LoopStretch

/-!
  # A run of btcd's loop that may change the header of the main stack on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop

/-- The proofs about the job `j` and the turn `w` do not need the address and the capacity of the
table of the main stack as inputs. So verifyWitnessProgram may take another table. -/
structure Freed (j : Job) (w : Turn) : Prop where
  /-- The premises of the proofs do not depend on the header. -/
  extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m
  /-- The bound of the stack in the goroutine is no part of the header. -/
  guard : Span (headless j.pl.vm w.I) (w.g + 16) 8

end BtcLean.Impl.ISA.RV64.Loop
