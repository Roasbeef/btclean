import BtcLean.Impl.ISA.BlockImages.CoreSizesRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant

/-!
# The largest sizes of two vectors of `ConnectBlock`

The function compares the number of transactions with the largest number of records in a vector.
The compiler put the two bounds into the read-only data of the binary.

Checked claims:

* `VectorLimits.words`: the values of the two bounds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The two bounds. -/
structure VectorLimits (p : Permissions) (m : Memory) : Prop where
  /-- For the data for the script checks. -/
  spent : Constant p coreRV64MostSpentBase coreRV64MostSpent m
  /-- For the undo data. -/
  undo : Constant p coreRV64MostUndoBase coreRV64MostUndo m

/-- The bounds survive changes of writable bytes. -/
theorem VectorLimits.frozen (h : VectorLimits p m) (keep : Frozen p m heap) :
    VectorLimits p heap := ⟨h.spent.frozen keep, h.undo.frozen keep⟩

/-- Their values. -/
theorem VectorLimits.words (h : VectorLimits p m) :
    (Shown p.readable 8 (9685824#64, 8) ∧ Fixed p.writable (9685824#64, 8) ∧
      readLE m 9685824#64 8 = 498560650640798688#64) ∧
    (Shown p.readable 8 (9401176#64, 8) ∧ Fixed p.writable (9401176#64, 8) ∧
      readLE m 9401176#64 8 = 384307168202282325#64) :=
  ⟨Constant.word (code := coreRV64MostSpent) h.spent (by decide) (by decide),
    Constant.word (code := coreRV64MostUndo) h.undo (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Chain
