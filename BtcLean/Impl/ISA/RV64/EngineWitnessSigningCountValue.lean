import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountData

/-!
  # The RV64 writer reads the effective input count

  Checked claims:
  * The count is the length of the independent modified input list.
  * The selected input and transaction limits put the result in 1..32768.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

/-- The selected mode determines how many records the body writes. -/
def inputCount (body : TxBody) (method : UInt8) : Nat :=
  if anyoneCanPay method.toUInt32 then 1 else body.inputs.val.length

/-- This is the length of the independent modified transaction's
input vector for every valid selected index. -/
theorem inputCount_eq (valid : i < body.inputs.val.length) (code : Script) :
    inputCount body method =
      (LegacySigning.modified body i code method.toUInt32).inputs.val.length := by
  change _ = (LegacyInputs.signing code i method.toUInt32 body.inputs).val.length
  unfold inputCount
  split
  · rename_i single
    rw [LegacyInputs.signing_single single valid]; rfl
  rename_i many
  rw [LegacyInputs.signing, ite_eq_right many, LegacyInputs.patched_eq, List.length_mapIdx]

/-- A selected input gives a positive count bounded by the original
transaction's measured input limit. -/
theorem inputCount_bounds (valid : i < body.inputs.val.length) (limits : TxLimits body) :
    0 < inputCount body method ∧ inputCount body method ≤ 2 ^ 15 := by
  have bound := limits.inputs
  unfold inputCount
  split <;> omega

/-- The measured input length follows from the actual edited slice. -/
theorem SerializerData.count {script : Script} (data : SerializerData body i method ptr script m) :
    readLE m (signingSP + 72 + 16) 8 = word (inputCount body method) := by
  change readLE m (signingSP + 80 + 8) 8 = _
  rw [data.fields.inputs.2, inputCount]
  split <;> rfl

/-- The installed image at slot two supplies the count writer. -/
theorem SigningSerial.compact (images : SigningSerial m) :
    Loaded live old m btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf
      (TextAccess permissions btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size) :=
  images 2 rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
