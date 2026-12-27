import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # A new big integer of Go on x86-64

  The layout is the same as on RV64. The permissions include the check that an
  address is canonical.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Big Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function has returned a new integer at `a` with the value `z`. Its
slice is new, too, and it has at most 64 words. -/
def NewBig (G : Program) (m heap : Memory) (a : Word) (z : Int) : Prop :=
  ∃ d len cap, Fresh G.base m heap [] (a, 32) ∧ Fresh G.base m heap [] (d, 8 * cap) ∧
    Owned (reads G.p) (writes G.p) 8 (a, 32) ∧ Owned (reads G.p) (writes G.p) 8 (d, 8 * cap) ∧
    Apart (a, 32) (d, 8 * cap) ∧ Big heap a d len cap z ∧ cap ≤ 64

end BtcLean.Impl.ISA.X86.Go
