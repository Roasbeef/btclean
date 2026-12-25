import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.KeyHash
import BtcLean.Impl.ISA.Spend.SerializerSize

/-!
  # A transaction with one input and one output

  Checked claims:
  * Its serialization is at most 100 bytes longer than both scripts.
  * The tokenizer reads the entire P2SH locking script.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Serialize

/-- The size of a transaction with one input and one output. -/
theorem spend_length {body : TxBody} {x : TxIn} {y : TxOut} (ins : body.inputs.val = [x])
    (outs : body.outputs.val = [y]) : (Codec.encode body).length ≤
      x.scriptSig.code.val.length + y.scriptPubKey.code.val.length + 100 := by
  have seq (v : UInt32) : (Codec.encode v).length = 4 := encodeBitVecLE_length 4 _
  have amount (v : UInt64) : (Codec.encode v).length = 8 := encodeBitVecLE_length 8 _
  have a := CompactSize.encode_length_le (UInt64.ofNat x.scriptSig.code.val.length)
  have b := CompactSize.encode_length_le (UInt64.ofNat y.scriptPubKey.code.val.length)
  have c := CompactSize.encode_length_le (UInt64.ofNat 1)
  have id : x.prevout.txid.bytes.length = 32 := x.prevout.txid.property
  have first : (Codec.encode body.inputs).length = (encodeCountedList body.inputs).length := rfl
  rw [encodeCountedList, ins, encodeElems, encodeElems, List.append_nil, List.length_append,
    SerializerInputs.fields] at first
  rw [← SerializerOutputs.complete, SerializerOutputs.bytes, outs]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_nil,
    encodeElems, SerializerOutputs.fields, List.length_append, seq, amount, first, id]
  omega

/-- The tokenizer reads the three opcodes of a P2SH output. -/
theorem scriptHash_parses {h : List UInt8} (size : h.length = 20) :
    Parses (payToScriptHashScript h) := by
  have read := Script.Token.read_pushEncoding (data := h) (by omega) [135]
  rw [size] at read
  rw [show payToScriptHashScript h = 169 :: 20 :: (h ++ [135]) by simp [payToScriptHashScript]]
  exact (parses_cons _ _).mpr ⟨⟨169, []⟩, _, rfl, (parses_cons _ _).mpr ⟨_, _, read,
    (parses_cons _ _).mpr ⟨⟨135, []⟩, [], rfl, parses_nil⟩⟩⟩

end BtcLean.Impl.ISA.Spend
