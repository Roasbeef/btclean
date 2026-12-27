import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # An edited input record of calcSignatureHash

  An input keeps its outpoint. Its script header and its sequence depend on
  the hash type and on the signed index.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An edited input record relative to the memory before the edits. -/
structure InputRow (m heap : Memory) (row ptr len : Word) (clear : Bool) : Prop where
  /-- The outpoint is unchanged. -/
  outpoint : ∀ b < 40, heap (row + word b) = m (row + word b)
  /-- The script pointer. -/
  ptr : readLE heap (row + 40) 8 = ptr
  /-- The script length. -/
  len : readLE heap (row + 48) 8 = len
  /-- The script capacity. -/
  full : (readLE heap (row + 48) 8).toNat ≤ (readLE heap (row + 56) 8).toNat ∧
    (readLE heap (row + 56) 8).toNat < 2 ^ 63
  /-- The sequence is zero or unchanged. -/
  sequence : readLE heap (row + 88) 4 = if clear then 0 else readLE m (row + 88) 4

end BtcLean.Impl.ISA.Spend.Signing
