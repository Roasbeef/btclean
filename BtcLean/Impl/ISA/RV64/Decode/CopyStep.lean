import BtcLean.Impl.ISA.RV64.Decode.Moved

/-!
  # One round of the loop that copies the scripts

  Checked claims: none. The module has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The memory `heap` differs from `m` by one cell and its bytes at offset `o`. -/
structure CopyStep (W K : List (Word × Nat)) (Z : Word) (o : Nat) (c : Word × List UInt8)
    (m heap : Memory) : Prop where
  /-- Other parts of the transaction are kept. -/
  other : Outside W (Hits (c.1, 24)) m heap
  /-- Other parts of the new array are kept. -/
  array : ∀ o' n, o' + n ≤ o → Same (Z + BitVec.ofNat 64 o', n) m heap
  /-- The staged scripts are kept. -/
  kept : ∀ q ∈ K, Same q m heap
  /-- The slice points into the array. -/
  moved : Moved heap Z o c

end BtcLean.Impl.ISA.RV64.Decode
