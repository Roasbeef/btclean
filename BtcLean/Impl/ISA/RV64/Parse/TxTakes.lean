import BtcLean.Impl.ISA.RV64.Parse.HashStack
import BtcLean.Impl.ISA.RV64.Parse.TakeWhole

/-!
  # The smallest size of a transaction

  Checked claims:
  * `tx_size`: a transaction has at least ten bytes.
  * `tx_takes`: the decoder takes at least ten bytes for a transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Serialize

variable {tx : Tx} {bs rest : List UInt8}

/-- A transaction has at least ten bytes. -/
theorem tx_size (tx : Tx) : 10 ≤ (Codec.encode tx).length := by
  have less := body_short (tx := tx) (Nat.lt_succ_self _)
  refine Nat.le_trans ?_ (Nat.le_of_lt_succ less)
  obtain ⟨version, ins, outs, time⟩ := tx.body
  have one := size_length (UInt64.ofNat ins.val.length)
  have two := size_length (UInt64.ofNat outs.val.length)
  change _ ≤ (Codec.encode version ++ ((CompactSize.encode (UInt64.ofNat ins.val.length) ++
    encodeElems ins.val) ++ ((CompactSize.encode (UInt64.ofNat outs.val.length) ++
      encodeElems outs.val) ++ Codec.encode time))).length
  have first : (Codec.encode version).length = 4 := rfl
  have last : (Codec.encode time).length = 4 := rfl
  simp only [List.length_append, first, last]
  omega

/-- The decoder takes at least ten bytes for a transaction. -/
theorem tx_takes (found : Codec.decode bs = some (tx, rest)) : rest.length + 10 ≤ bs.length := by
  have size := tx_size tx
  rw [Codec.decode_canonical _ _ _ found, List.length_append]
  omega

end BtcLean.Impl.ISA.RV64.Parse
