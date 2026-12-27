import BtcLean.Impl.ISA.BlockImages.CoreParseRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant

/-!
  # The largest vectors on RV64

  A vector refuses to grow above a number of records that depends on the size
  of a record. The readers load these numbers from the read-only data of the
  binary.

  Checked claims:
  * `Mosts.frozen`: the numbers survive changes of writable bytes.
  * `Mosts.words`: their values.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- The largest numbers of inputs, outputs and witness items. -/
structure Mosts (p : Permissions) (m : Memory) : Prop where
  /-- Inputs. -/
  input : Constant p coreRV64MostInputsBase coreRV64MostInputs m
  /-- Outputs. -/
  output : Constant p coreRV64MostOutputsBase coreRV64MostOutputs m
  /-- Witness items. -/
  item : Constant p coreRV64MostItemsBase coreRV64MostItems m

variable {p : Permissions} {m heap : Memory}

/-- The numbers survive changes of writable bytes. -/
theorem Mosts.frozen (h : Mosts p m) (keep : Frozen p m heap) : Mosts p heap :=
  ⟨h.input.frozen keep, h.output.frozen keep, h.item.frozen keep⟩

/-- The three numbers. -/
theorem Mosts.words (h : Mosts p m) :
    (Shown p.readable 8 (9417856#64, 8) ∧ Fixed p.writable (9417856#64, 8) ∧
      readLE m 9417856#64 8 = 88686269585142075#64) ∧
    (Shown p.readable 8 (9389232#64, 8) ∧ Fixed p.writable (9389232#64, 8) ∧
      readLE m 9389232#64 8 = 230584300921369395#64) ∧
    (Shown p.readable 8 (9401176#64, 8) ∧ Fixed p.writable (9401176#64, 8) ∧
      readLE m 9401176#64 8 = 384307168202282325#64) :=
  ⟨Constant.word (code := coreRV64MostInputs) h.input (by decide) (by decide),
    Constant.word (code := coreRV64MostOutputs) h.output (by decide) (by decide),
    Constant.word (code := coreRV64MostItems) h.item (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Parse
