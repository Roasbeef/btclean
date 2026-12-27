import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.RV64.Chain.AcceptState
import BtcLean.Impl.ISA.RV64.Chain.Go.Returned

/-!
  # The stretches of the first part of maybeAcceptBlockHeader

  The first part of the function only reads the maps of the index. Each stretch
  of it ends at a fixed address or with a return.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go

/-- The function returns before it changes the index. Both locks are free, and
the result satisfies `out`. -/
def Stopped (S : Given) (i v : Word) (out : (Nat → Word) → Memory → Prop) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Still S.I S.start heap ∧ readLE heap (i + 40#64) 4 = 0#64 ∧ readLE heap v 4 = 0#64 ∧ out q heap

/-- The run has reached the address `at_`, or the function has returned. -/
def AcceptPhase (G : Program) (S : Given) (u : Nat → Word) (m : Memory) (i v p : Word)
    (cost e : Nat) (out : (Nat → Word) → Memory → Prop) (at_ : Word)
    (more : Word → Memory → Prop) (t : State) : Prop :=
  Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ (acceptWrites u i v) cost (Stopped S i v out) t ∨
    t.pc = at_ ∧ ∃ a, AcceptState G S u m i v p a cost e t.regs t.mem ∧ more a t.mem

end BtcLean.Impl.ISA.RV64.Chain
