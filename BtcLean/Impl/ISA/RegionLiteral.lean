import BtcLean.Impl.ISA.Region
import Lean

/-!
  # Small literals for large linked symbols

  Reducing an interpreter array again for every dispatch or stack store
  can exhaust the elaborator's memory. Quote a region as a small array
  once. The evaluator only proposes bytes. A kernel decision must prove
  the proposed array equals the corresponding slice of the large image.

  Checked claims:
  * The concrete value returned by isa_region carries a proof of equality
    with the selected range, including the usual truncation at the end.
-/

namespace BtcLean.Impl.ISA

/-- A concrete instruction range and its equality to the loaded symbol's bytes. -/
def checkedRegion (code : Array (BitVec 8)) (off len : Nat)
    (bytes : Array (BitVec 8)) (cert : bytes = region code off len) :
    { data : Array (BitVec 8) // data = region code off len } :=
  ⟨bytes, cert⟩

open Lean Elab Term Meta in
/-- Materialize a small linked range once. The kernel checks the
literal against the defining image before a block can use it. -/
elab "isa_region " image:ident start:num size:num : term => do
  let bytesType := toTypeExpr (Array (BitVec 8))
  let src ← elabTerm image (some bytesType)
  let off := start.getNat
  let count := size.getNat
  let bytes ← unsafe evalExpr (Array (BitVec 8)) bytesType src
  let literal := toExpr (bytes.extract off (off + count))
  let target ← mkAppM ``region #[src, toExpr off, toExpr count]
  let eq ← mkEq literal target
  let proof ← elabTerm (← `(by rfl)) (some eq)
  mkAppM ``checkedRegion #[src, toExpr off, toExpr count, literal, proof]

end BtcLean.Impl.ISA
