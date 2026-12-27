import BtcLean.Impl.ISA.BlockRules.Sizes

/-!
  # The parts of a serialized transaction

  btcd keeps the serialization of a transaction from a block. To get the message
  for the id it cuts the marker, the flag and the witnesses out.

  Checked claims:
  * `encode_parts`: the first four bytes, the inputs with the outputs and the last
    four bytes of the serialization are the message for the id.
  * `encode_plain`: a transaction without witnesses is serialized as this message.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Serialize

/-- The parts of a serialization with witnesses. The version is `a`, the inputs
and the outputs are `mid`, the witnesses are `wit` and the lock time is `t`. -/
theorem encode_parts {tx : Tx} (h : carries tx = true) : ∃ a mid wit t : List UInt8,
    a.length = 4 ∧ t.length = 4 ∧ 2 ≤ mid.length ∧
      Codec.encode tx = a ++ ([0, 1] ++ (mid ++ (wit ++ t))) ∧
      Codec.encode tx.body = a ++ (mid ++ t) := by
  rw [carries_iff] at h
  cases tx with
  | legacy => exact absurd h (by simp [Tx.isSegWit])
  | empty => exact absurd h (by simp [Tx.isSegWit])
  | segwit version ins outs lockTime some =>
    refine ⟨Codec.encode version, Codec.encode (segwitInputs ins) ++ Codec.encode outs,
      encodeElems (segwitWitnesses ins), Codec.encode lockTime, encodeBitVecLE_length 4 _,
      encodeBitVecLE_length 4 _, ?_, ?_, ?_⟩
    · have pos (n : Nat) : 1 ≤ width n := by unfold width; split_ifs <;> omega
      rw [List.length_append, list_length, list_length]
      have := pos (segwitInputs ins).val.length
      have := pos outs.val.length
      omega
    · change Codec.encode version ++ 0x00 :: 0x01 :: (Codec.encode (segwitInputs ins) ++
        Codec.encode outs ++ encodeElems (segwitWitnesses ins) ++ Codec.encode lockTime) = _
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · change Codec.encode version ++ (Codec.encode (segwitInputs ins) ++
        (Codec.encode outs ++ Codec.encode lockTime)) = _
      simp only [List.append_assoc]

/-- Without witnesses there is nothing to cut out. -/
theorem encode_plain {tx : Tx} (h : carries tx = false) :
    Codec.encode tx = Codec.encode tx.body := by
  rw [carries_iff] at h
  cases tx with
  | legacy => rfl
  | empty => rfl
  | segwit => exact absurd h (by simp [Tx.isSegWit])

end BtcLean.Impl.ISA.BlockRules
