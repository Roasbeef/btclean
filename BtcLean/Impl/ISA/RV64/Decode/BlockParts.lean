import BtcLean.Block.Block
import BtcLean.Impl.ISA.RV64.Decode.TxParts

/-!
  # The parts of an encoded block

  Checked claims:

  * `block_of_parts`: a header, a count and transactions encode a block.
  * `parts_of_block`: every encoded block has these parts.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.ISA.BlockRules
open BtcLean.Serialize

variable {bs t r rest : List UInt8} {n : UInt64} {h : BlockHeader} {txs : List Tx}
  {b : BtcLean.Block}

/-- A block is a header and a vector of transactions. -/
private theorem block_pair (one : Codec.decode bs = some (h, t)) : Codec.decode bs =
    (Codec.decode (α := CountedList Tx) t).map fun y => ((⟨h, y.1⟩ : BtcLean.Block), y.2) := by
  change (decodeProd bs).map _ = _
  rw [decodeProd, one]
  change (Option.bind (Codec.decode (α := CountedList Tx) t) _).map _ = _
  cases Codec.decode (α := CountedList Tx) t <;> rfl

/-- A header, a count and transactions encode a block. -/
theorem block_of_parts (one : Codec.decode bs = some (h, t))
    (two : CompactSize.decode t = some (n, r))
    (three : decodeElems n.toNat r = some (txs, rest)) :
    ∃ b : BtcLean.Block, Codec.decode bs = some (b, rest) ∧ b.header = h ∧ b.txs.val = txs := by
  obtain ⟨ys, rfl, whole⟩ := counted_yes two three
  refine ⟨⟨h, ys⟩, ?_, rfl, rfl⟩
  rw [block_pair one, whole]
  rfl

/-- Every encoded block has these parts. -/
theorem parts_of_block (found : Codec.decode bs = some (b, rest)) : ∃ t n r,
    Codec.decode bs = some (b.header, t) ∧ CompactSize.decode t = some (n, r) ∧
      decodeElems n.toNat r = some (b.txs.val, rest) := by
  rcases one : Codec.decode (α := BlockHeader) bs with _ | ⟨h, t⟩
  · change (decodeProd bs).map _ = _ at found
    rw [decodeProd, one] at found
    cases found
  rw [block_pair one] at found
  rcases two : Codec.decode (α := CountedList Tx) t with _ | ⟨ys, r⟩
  · rw [two] at found
    cases found
  rw [two] at found
  cases found
  obtain ⟨n, r, count, items⟩ := counted_parts two
  exact ⟨t, n, r, rfl, count, items⟩

end BtcLean.Impl.ISA.RV64.Decode
