import BtcLean.Impl.ISA.Core.LegacyCount

/-!
  # The source record for each ordinary Core signing input

  A writer index counts emitted inputs. ANYONECANPAY replaces the
  source index with the selected transaction index. Under NONE and
  SINGLE, the other inputs keep their outpoints and clear their
  sequences.

  Checked claims:
  * Each active writer position selects an existing input.
  * The selected source is exactly the position carrying script data.
  * The four emitted fields and sequence extend the independent prefix.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash Spend

variable {body : TxBody} {i j : Nat} {method : UInt32}

/-- The original input at the active serialization position. -/
def inputSource (i j : Nat) (method : UInt32) : Nat :=
  if anyoneCanPay method then i else j

/-- The writer position that carries the selected signing script. -/
def selectedInput (i : Nat) (method : UInt32) : Nat :=
  if anyoneCanPay method then 0 else i

/-- Only the other inputs clear their sequences under NONE or SINGLE. -/
def inputSequence (i j : Nat) (method : UInt32) (x : TxIn) : UInt32 :=
  if !(j == selectedInput i method) && (isNone method || isSingle method) then 0 else x.sequence

/-- Every active cursor denotes a real input in the original transaction. -/
theorem inputSource_valid (valid : i < body.inputs.val.length)
    (active : j < inputCount body method) : inputSource i j method < body.inputs.val.length := by
  unfold inputCount at active
  unfold inputSource
  split <;> simp_all

/-- The selected position occurs in the effective input range. -/
theorem selectedInput_valid (valid : i < body.inputs.val.length) (method : UInt32) :
    selectedInput i method < inputCount body method := by
  unfold selectedInput inputCount
  split <;> simp_all

/-- Among active positions only the script-bearing position selects
the original transaction index. -/
theorem inputSource_selected (active : j < inputCount body method) :
    inputSource i j method = i ↔ j = selectedInput i method := by
  unfold inputCount at active
  unfold inputSource selectedInput
  split <;> simp_all

/-- At every active position the encoded stream appends the original
outpoint, the selected or empty script and the method's sequence. -/
theorem record_step (valid : i < body.inputs.val.length) (code : Script)
    (active : j < inputCount body method) :
    let b := LegacySigning.modified body i code method
    let x := body.inputs.val[inputSource i j method]'(inputSource_valid valid active)
    let script := if j == selectedInput i method then code.code.val else []
    SerializerInputs.bytes b (j + 1) = SerializerInputs.bytes b j ++
      x.prevout.txid.bytes ++ Codec.encode x.prevout.vout ++
      CompactSize.encode (UInt64.ofNat script.length) ++ script ++
      Codec.encode (inputSequence i j method x) := by
  intro b x script
  have live : j < b.inputs.val.length := by
    rw [show b = LegacySigning.modified body i code method from rfl, ← inputCount_eq valid code]
    exact active
  rw [SerializerInputs.step live, SerializerInputs.fields]
  by_cases one : anyoneCanPay method
  · have zero : j = 0 := by simpa [inputCount, one] using active
    subst j
    simp only [b, x, script, LegacySigning.modified, LegacyInputs.signing_single one valid,
      List.getElem_cons_zero, inputSource, selectedInput, inputSequence, one, ↓reduceIte,
      BEq.rfl, Bool.not_true, Bool.false_and, Bool.false_eq_true, List.append_assoc]
  have same : b.inputs.val = body.inputs.val.mapIdx (LegacyInputs.replace code i method) := by
    simp only [b, LegacySigning.modified, LegacyInputs.signing, one, Bool.false_eq_true, ↓reduceIte,
      LegacyInputs.patched_eq]
  simp only [same, List.getElem_mapIdx, x, script, LegacyInputs.replace, inputSequence,
    inputSource, selectedInput, one, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  split <;> rfl

end BtcLean.Impl.ISA.Core.Legacy
