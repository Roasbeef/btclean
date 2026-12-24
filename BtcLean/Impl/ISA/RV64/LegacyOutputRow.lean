import BtcLean.Impl.ISA.RV64.LegacyInputRow

/-!
  # An edited output record of RV64 calcSignatureHash

  An output is blank, or it keeps all its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (signingWrite blankRow)
open BtcLean.Impl.ISA.Spend (rowAt pass read_same)

variable {p : Permissions} {c : Copy} {m heap out : Memory} {i q : Nat} {ptr len cap : Word}
  {blanked cleared : Bool}

/-- An edited output record relative to the memory before the edits. -/
structure OutputRow (m heap : Memory) (row : Word) (blank : Bool) : Prop where
  /-- Without an edit the record is unchanged. -/
  same : blank = false → ∀ b < 32, heap (row + word b) = m (row + word b)
  /-- A blank output has the value -1 and no script. -/
  blank : blank = true →
    readLE heap row 8 = -1 ∧ readLE heap (row + 8) 8 = 0 ∧ readLE heap (row + 16) 8 = 0

end BtcLean.Impl.ISA.RV64.Legacy
