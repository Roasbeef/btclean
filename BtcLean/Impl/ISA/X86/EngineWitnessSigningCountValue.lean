import BtcLean.Impl.ISA.X86.ExecuteSerializerInputCount
import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamWritten

/-!
  # The number of inputs in the signed transaction

  Checked claims:
  * The header at the resumed caller still describes the
    selected singleton or full input vector.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}


open BtcLean.Script.Sighash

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

/-- The version service and the body frame preserve the current
input length in the working header. -/
theorem VersionWritten.inputLength (written : VersionWritten method tx.body.version q t)
    (entry : SerializerAt tx i hash sig method ptr x r q) :
    readLE t.mem (signingSP + 72 + 16) 8 = word (inputCount tx.body method) := by
  have count := (written.frame.serializerHeader entry.data.header).length
  rw [count, inputCount]
  split <;> rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
