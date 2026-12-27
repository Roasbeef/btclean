import BtcLean.Impl.ISA.RV64.Access

/-!
  # Readable regions of memory

  A region is a pair of a start and a size.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The program may read these bytes, and the start is a multiple of `al`. -/
structure Shown (read : Word → Prop) (al : Nat) (r : Word × Nat) : Prop where
  /-- The start of the region is aligned. -/
  aligned : r.1.toNat % al = 0
  /-- The bytes can be read. -/
  read : Span read r.1 r.2

end BtcLean.Impl.ISA.Symbolic
