import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # The question about a soft fork in btcd's memory

  The structure deploymentChecker has two pointers: the parameters of the fork and the
  chain. btcd passes it as an interface value, so it lies in an object of its own.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The object at `a` asks for the fork at `d` on the chain at `b`. -/
structure CheckerAt (G : Program) (m : Memory) (a d b : Word) : Prop where
  /-- The pointer is not nil. -/
  some : a ≠ 0#64
  /-- The object can be read. -/
  shown : Shown G.p.readable 8 (a, 16)
  /-- The parameters of the fork. -/
  fork : readLE m a 8 = d
  /-- The chain. -/
  chain : readLE m (a + 8#64) 8 = b

variable {G : Program} {m m' : Memory} {a d b : Word}

/-- Only the bytes of the object matter. -/
theorem CheckerAt.same (h : CheckerAt G m a d b) (same : Same (a, 16) m m') :
    CheckerAt G m' a d b := by
  refine ⟨h.some, h.shown, ?_, ?_⟩
  · rw [← h.fork]
    exact same.read (by region)
  · rw [← h.chain]
    exact same.read (by region)

end BtcLean.Impl.ISA.RV64.Go
