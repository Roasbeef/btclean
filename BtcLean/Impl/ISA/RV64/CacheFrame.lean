import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.HasherPoint
import BtcLean.Impl.ISA.StackNested

/-!
  # The fixed parts of a function of the signature cache on RV64

  Behind its prologue a function keeps the caller's registers and the stack
  guard in fixed slots. The frame says where these slots are and which parts of
  the stack block the body writes.

  Checked claims:
  * The slots and the parts that the body writes lie in the stack block and
    have no common byte.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word)
open Hasher (Routine slots)
open StackBlock (Nested Within)

/-- The fixed parts of a function: its code and frame, the slots of the saved
registers and of the stack guard, the stack block with the frames of the
functions that it calls, and the parts of this block that its body writes. -/
structure Frame where
  /-- The code and the frame. -/
  routine : Routine
  /-- The slot of each saved register. -/
  table : List (Word × Nat)
  /-- The slot of the stack guard. -/
  own : Word
  /-- The stack block. -/
  zone : Word × Nat
  /-- The parts that the body writes. -/
  free : List (Word × Nat)
  /-- The frame lies in the stack block. -/
  fit : Nested zone routine.zone 0 := by decide
  /-- So do the parts that the body writes. -/
  inside : Within zone free := by decide
  /-- The slots lie outside these parts. -/
  clear : ∀ q ∈ slots table own, ∀ f ∈ free, ∀ i : Fin q.2,
    f.2 ≤ (q.1 + BitVec.ofNat 64 i.val - f.1).toNat := by decide
  /-- They lie in the stack block. -/
  held : ∀ q ∈ slots table own, (q.1 - zone.1).toNat + q.2 ≤ zone.2 := by decide

end BtcLean.Impl.ISA.RV64.CacheTables
