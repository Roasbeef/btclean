import BtcLean.Impl.ISA.StackSpared
import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # Reads of spared bytes

  Checked claims:
  * A read of spared bytes keeps its value.
  * A byte stays spared across every step.
  * A readable spared byte is an input.
-/

namespace BtcLean.Impl.ISA.StackArea

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)

variable {H : GoHeap} {a : StackArea} {m heap : Memory} {x b : Word} {spent n : Nat}
  {p : Permissions}

/-- A read of spared bytes keeps its value. -/
theorem Step.reads (step : a.Step H spent m heap) (span : Span (a.Spared H m) b n) :
    readLE heap b n = readLE m b n :=
  Spend.TxRead.Spans.keep (P := a.Spared H m) (fun x h => step.kept x h.safe h.away) span

/-- A byte stays spared across every step. -/
theorem Spared.after (h : a.Spared H m x) (step : a.Step H spent m heap) : a.Spared H heap x :=
  ⟨h.away, h.safe.grown step.grown⟩

/-- A readable spared byte is an input. -/
theorem Spared.input (h : a.Spared H m x) (read : p.readable x) : a.Input p H m x :=
  ⟨read, h.away, h.safe⟩

end BtcLean.Impl.ISA.StackArea
