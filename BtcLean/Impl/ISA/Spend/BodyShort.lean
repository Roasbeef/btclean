import BtcLean.Impl.ISA.Spend.SerializerSize
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # The length of a transaction in the example layout

  Checked claims:
  * A transaction that fits the regions of the layout has a serialization
    shorter than 1 GiB.
  * An output has at most 17 bytes more than its script.
-/

namespace BtcLean.Impl.ISA.Spend.TxLimits

open Serialize

private theorem script_size (s : Script) :
    (Codec.encode s).length ≤ 9 + s.code.val.length := by
  change (encodeCountedList s.code).length ≤ _
  have := CompactSize.encode_length_le (UInt64.ofNat s.code.val.length)
  simp only [encodeCountedList, Packed.encodeElems_uint8, List.length_append]
  omega

private theorem inputs_size (xs : List TxIn) : (encodeElems xs).length ≤
    49 * xs.length + (xs.map fun x => x.scriptSig.code.val.length).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have one : (Codec.encode x).length ≤ 49 + x.scriptSig.code.val.length := by
      have := script_size x.scriptSig
      change ((Codec.encode x.prevout.txid ++ Codec.encode x.prevout.vout) ++
        (Codec.encode x.scriptSig ++ Codec.encode x.sequence)).length ≤ _
      have a : (Codec.encode x.prevout.vout).length = 4 := rfl
      have b : (Codec.encode x.sequence).length = 4 := rfl
      simp only [List.length_append, Bytes.encode_length, a, b]
      omega
    rw [encodeElems, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- An output has at most 17 bytes besides its script. -/
theorem outputs_size (xs : List TxOut) : (encodeElems xs).length ≤
    17 * xs.length + (xs.map fun x => x.scriptPubKey.code.val.length).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have one : (Codec.encode x).length ≤ 17 + x.scriptPubKey.code.val.length := by
      have := script_size x.scriptPubKey
      change (Codec.encode x.value ++ Codec.encode x.scriptPubKey).length ≤ _
      have a : (Codec.encode x.value).length = 8 := rfl
      simp only [List.length_append, a]
      omega
    rw [encodeElems, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The transaction is shorter than 1 GiB. -/
theorem short {body : TxBody} (h : TxLimits body) : (Codec.encode body).length < 2 ^ 30 := by
  have ins := inputs_size body.inputs.val
  have outs := outputs_size body.outputs.val
  have a := h.inputs
  have b := h.outputs
  have c := h.unlocking
  have d := h.locking
  have e := CompactSize.encode_length_le (UInt64.ofNat body.inputs.val.length)
  have f := CompactSize.encode_length_le (UInt64.ofNat body.outputs.val.length)
  change (Codec.encode body.version ++
    ((CompactSize.encode (UInt64.ofNat body.inputs.val.length) ++ encodeElems body.inputs.val) ++
      ((CompactSize.encode (UInt64.ofNat body.outputs.val.length) ++
        encodeElems body.outputs.val) ++ Codec.encode body.lockTime))).length < _
  have v : (Codec.encode body.version).length = 4 := rfl
  have l : (Codec.encode body.lockTime).length = 4 := rfl
  simp only [List.length_append, v, l]
  omega

end BtcLean.Impl.ISA.Spend.TxLimits
