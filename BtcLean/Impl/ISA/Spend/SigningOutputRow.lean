import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # An edited output record of calcSignatureHash

  An output is blank, or it keeps all its bytes.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An edited output record relative to the memory before the edits. -/
structure OutputRow (m heap : Memory) (row : Word) (blank : Bool) : Prop where
  /-- Without an edit the record is unchanged. -/
  same : blank = false → ∀ b < 32, heap (row + word b) = m (row + word b)
  /-- A blank output has the value -1 and no script. -/
  blank : blank = true →
    readLE heap row 8 = -1 ∧ readLE heap (row + 8) 8 = 0 ∧ readLE heap (row + 16) 8 = 0 ∧
      readLE heap (row + 24) 8 = 0

end BtcLean.Impl.ISA.Spend.Signing
