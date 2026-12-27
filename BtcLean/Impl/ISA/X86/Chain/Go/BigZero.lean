import BtcLean.Impl.ISA.RV64.Chain.Go.BigZero
import BtcLean.Impl.ISA.X86.Chain.Go.NewBig

/-!
  # The integer zero of Go on x86-64

  Checked claims:
  * `NewBig.zero`: a function that returns new, cleared memory returns zero.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Big Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {m heap : Memory} {a : Word}

/-- New, cleared memory is a new integer with the value zero. -/
theorem NewBig.zero (fresh : Fresh G.base m heap [] (a, 32))
    (obj : Owned (reads G.p) (writes G.p) 8 (a, 32)) (zeros : Zeros heap a 32) :
    NewBig G m heap a 0 :=
  ⟨0#64, 0, 0, fresh, fun _ hit => absurd hit (Nat.not_lt_zero _), obj, owned_empty 8,
    fun _ _ hit => absurd hit (Nat.not_lt_zero _), Big.of_zeros zeros, by decide⟩

end BtcLean.Impl.ISA.X86.Go
