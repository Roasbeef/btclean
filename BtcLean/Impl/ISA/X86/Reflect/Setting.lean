import BtcLean.Impl.ISA.X86.Reflect.Run

/-!
  # The fixed data of checked stretches on x86-64

  A function runs in stretches. The kernel checks each one by computation.
  The generator of the descriptions does not have to be trusted.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)

/-- The fixed data of a run. -/
structure Setting where
  /-- The named words. -/
  table : Table
  /-- The memory ranges. -/
  shapes : List Shape
  /-- The machine code. -/
  code : CodeNumeral

/-- Run a number of instructions and compare the result. -/
def Setting.check (G : Setting) (n : Nat) (s s' : Snapshot) : Bool :=
  match run G.table G.shapes G.code n s with
  | .ok r => r.fits s'
  | _ => false

end BtcLean.Impl.ISA.X86.Reflect
