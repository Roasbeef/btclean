import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.X86.Access

/-!
  # The record `RowsInput`

  The headers of `rows` start at `src`. They and the bytes are in use in the
  memory `base` and lie outside the stack `S`.

  Checked claims: none. The module only states the type for `RowsInput`.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (UserSpan)

/-- The headers of `rows` start at `src`. They and the bytes are in use in
the memory `base` and lie outside the stack `S`. -/
structure RowsInput {ok : Word → Prop} (H : Heap ok) (can : Word → Prop) (S : Word × Nat)
    (base : Memory) (src : Word) (rows : List StackRow) : Prop where
  /-- The headers. -/
  headers : RowsAt base src rows
  /-- Their copy fits in one request. -/
  few : rows.length ≤ 2048
  /-- The headers can be read. -/
  read : UserSpan can src (24 * rows.length)
  /-- They are in use. -/
  owned : H.Owned base src (24 * rows.length)
  /-- They are not on the stack. -/
  away : Apart S (src, 24 * rows.length)
  /-- The bytes can be read. -/
  rowRead : ∀ row ∈ rows, UserSpan can row.ptr row.bytes.length
  /-- They are in use. -/
  rowOwned : ∀ row ∈ rows, H.Owned base row.ptr row.bytes.length
  /-- They are not on the stack. -/
  rowAway : ∀ row ∈ rows, Apart S (row.ptr, row.bytes.length)

variable {ok can : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m : Memory} {src : Word}
  {rows : List StackRow} {mine : List (Word × Nat)} {k i n : Nat}

end BtcLean.Impl.ISA.Core
