import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.X86.HeapLibrary

/-!
  # The byte that prevector::insert appends on x86-64

  The caller passes the address of the byte.

  Checked claims:
  * The byte keeps its value while the call changes other ranges.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The byte to append, as the caller holds it. -/
structure SourceByte (p : Permissions) (H : Heap (Data p)) (m : Memory) (rs : List (Word × Nat))
    (src : Word) (b : UInt8) : Prop where
  /-- It can be read. -/
  read : UserSpan p.readable src 1
  /-- It is in use. -/
  own : H.Owned m src 1
  /-- The call does not change it. -/
  gap : ∀ r ∈ rs, Apart r (src, 1)
  /-- Its value. -/
  value : m src = b.toBitVec

end BtcLean.Impl.ISA.X86.CheckSig
