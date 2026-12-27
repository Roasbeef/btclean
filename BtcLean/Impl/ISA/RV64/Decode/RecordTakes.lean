import BtcLean.Impl.ISA.RV64.Parse.TxTakes

/-!
  # The bytes that one record takes

  Checked claims:

  * `input_takes`: an input takes its script and at least 41 bytes more.
  * `output_takes`: an output takes its script and at least nine bytes more.
  * `item_takes`: a witness item takes at least one byte more.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Serialize
open Parse (item_length)

variable {bs rest : List UInt8}

/-- A witness item takes at least one byte more than its own bytes. -/
theorem item_encoded (x : CountedList UInt8) : x.val.length + 1 ≤ (Codec.encode x).length := by
  change _ ≤ (CompactSize.encode (UInt64.ofNat x.val.length) ++ encodeElems x.val).length
  have one := Parse.size_length (UInt64.ofNat x.val.length)
  have two (l : List UInt8) : (encodeElems l).length = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      change (Codec.encode y ++ encodeElems ys).length = _
      rw [List.length_append, ih, List.length_cons, Nat.add_comm]
      rfl
  rw [List.length_append, two]
  omega

/-- A witness item takes at least one byte more than its own bytes. -/
theorem item_takes {x : CountedList UInt8} (h : Codec.decode bs = some (x, rest)) :
    rest.length + x.val.length + 1 ≤ bs.length := by
  have := item_encoded x
  rw [Codec.decode_canonical _ _ _ h, List.length_append]
  omega

/-- An input takes its script and at least 41 bytes more. -/
theorem input_takes {x : TxIn} (h : Codec.decode bs = some (x, rest)) :
    rest.length + x.scriptSig.code.val.length + 41 ≤ bs.length := by
  rw [Codec.decode_canonical _ _ _ h, List.length_append]
  have one := item_encoded x.scriptSig.code
  have two : (Codec.encode x.prevout.txid).length = 32 := x.prevout.txid.property
  change _ ≤ (((Codec.encode x.prevout.txid ++ Codec.encode x.prevout.vout) ++
    (Codec.encode x.scriptSig.code ++ Codec.encode x.sequence))).length + _
  have three : (Codec.encode x.prevout.vout).length = 4 := rfl
  have four : (Codec.encode x.sequence).length = 4 := rfl
  simp only [List.length_append]
  omega

/-- An output takes its script and at least nine bytes more. -/
theorem output_takes {x : TxOut} (h : Codec.decode bs = some (x, rest)) :
    rest.length + x.scriptPubKey.code.val.length + 9 ≤ bs.length := by
  rw [Codec.decode_canonical _ _ _ h, List.length_append]
  have one := item_encoded x.scriptPubKey.code
  change _ ≤ (Codec.encode x.value ++ Codec.encode x.scriptPubKey.code).length + _
  have two : (Codec.encode x.value).length = 8 := rfl
  simp only [List.length_append]
  omega

end BtcLean.Impl.ISA.RV64.Decode
