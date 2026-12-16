import BtcLean.Impl.ISA.Core.LegacyCount

/-!
  # The outpoint in the ordinary signing preimage

  Method one preserves the outpoint and sequence of every input.
  Only the selected position receives the processed script. Each
  intermediate prefix ends at a field boundary in that same record.

  Checked claims:
  * Each step serializes the current original outpoint, the selected
    script or an empty script, and the unchanged sequence.
  * The cursor after the transaction ID and after the output number
    agrees with the independent legacy signing preimage.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash
open Spend

variable {body : TxBody} {i j : Nat} {hash sig : List UInt8}

/-- The method-one input step emits the original outpoint, the current
position's script length and bytes, and the unmodified sequence. -/
theorem recordPoint_step (valid : i < body.inputs.val.length) (code : Script)
    (active : j < body.inputs.val.length) :
    let b := LegacySigning.modified body i code 1
    let x := body.inputs.val[j]
    let script := if j == i then code.code.val else []
    SerializerInputs.bytes b (j + 1) = SerializerInputs.bytes b j ++
      x.prevout.txid.bytes ++ Codec.encode x.prevout.vout ++
      CompactSize.encode (UInt64.ofNat script.length) ++ script ++ Codec.encode x.sequence := by
  intro b x script
  have live : j < b.inputs.val.length := by
    rw [show b = LegacySigning.modified body i code 1 from rfl, ← inputCount_eq valid code]
    exact active
  have same : b.inputs.val = body.inputs.val.mapIdx (LegacyInputs.replace code i 1) := by
    simp only [b, LegacySigning.modified, LegacyInputs.signing,
      show anyoneCanPay 1 = false from rfl, Bool.false_eq_true, ↓reduceIte,
      LegacyInputs.patched_eq]
  have elem : b.inputs.val[j] = LegacyInputs.replace code i 1 j x := by
    simp only [same, List.getElem_mapIdx, x]
  rw [SerializerInputs.step live, elem, SerializerInputs.fields]
  simp only [LegacyInputs.replace, show isNone 1 = false from rfl,
    show isSingle 1 = false from rfl, Bool.or_self, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, List.append_assoc, script]
  split <;> rfl

private theorem pointPrefix (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < body.inputs.val.length) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    let x := body.inputs.val[j]
    SerializerInputs.bytes b j ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout <+:
      legacyPreimage (keyHashCode hash sig) body i 1 := by
  intro b x
  have next : SerializerInputs.bytes b (j + 1) <+: legacyPreimage (keyHashCode hash sig)
      body i 1 := by
    have eq := records_take (method := 1) (n := j + 1) (sig := sig) valid
      (fun h => (show ¬isSingle 1 from by decide) h.1) size active
    exact eq ▸ List.take_prefix _ _
  apply List.IsPrefix.trans _ next
  rw [show b = LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1 from rfl,
    recordPoint_step valid _ active]
  exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

/-- Through the output number the writer prefix agrees with the
independent preimage of the selected method-one P2PKH input. -/
theorem recordPoint_take (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < body.inputs.val.length) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    let x := body.inputs.val[j]
    let chunk := SerializerInputs.bytes b j ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout
    (legacyPreimage (keyHashCode hash sig) body i 1).take chunk.length = chunk := by
  intro b x chunk
  obtain ⟨tail, eq⟩ := pointPrefix (sig := sig) valid size active
  rw [← eq]
  exact List.take_left

/-- Before the output number the writer has already emitted the
transaction ID of the same original input. -/
theorem recordTxid_take (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < body.inputs.val.length) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    let chunk := SerializerInputs.bytes b j ++ body.inputs.val[j].prevout.txid.bytes
    (legacyPreimage (keyHashCode hash sig) body i 1).take chunk.length = chunk := by
  intro b chunk
  have h := (List.prefix_append _ _).trans (pointPrefix (sig := sig) valid size active)
  obtain ⟨tail, eq⟩ := h
  rw [← eq]
  exact List.take_left

end BtcLean.Impl.ISA.Core.Legacy
