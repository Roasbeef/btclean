import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireComplete
import BtcLean.Impl.ISA.Spend.TxCopyOutputIndexed
import BtcLean.Impl.ISA.Spend.SerializerOutputs

/-!
  # The effective outputs in the RV64 serializer

  Checked claims:
  * The measured count matches the independent signing body.
  * Active slots retain their source row and measured script bytes.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The effective length agrees with the mode-specific count and fits
in the original allocation of at most 131072 rows. -/
theorem WireBody.outputLength (ctx : WireBody baseMem tx i h sig method ptr m) :
    ctx.effective.outputs.val.length =
      TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32 ∧
    ctx.effective.outputs.val.length ≤ 2 ^ 17 := by
  have size := ctx.data.data.2.measured ctx.data.regular ctx.data.fields.outputs ctx.data.outputs
  exact ⟨size.1, size.2.trans ctx.space.bounds.outputs⟩

/-- The active output has the amount, script, capacity and pointer
of the actual edited record at the same position. -/
theorem WireBody.outputIndexed (ctx : WireBody baseMem tx i h sig method ptr m)
    (active : n < ctx.effective.outputs.val.length) :
    TxCopy.OutputIndexed m (signingSP + 104) tx.body i n method.toUInt32
      ctx.effective.outputs.val[n] :=
  ctx.data.data.2.indexed (code := LegacyInputs.keyHashScript h sig ctx.size)
    ctx.data.regular ctx.data.fields.outputs ctx.data.outputs active

/-- The SHA stream after all inputs fits within four MiB. -/
theorem WireBody.inputSize (ctx : WireBody baseMem tx i h sig method ptr m) :
    (Codec.encode tx.body.version ++ Codec.encode ctx.effective.inputs).length ≤ 2 ^ 22 := by
  have before := SerializerInputs.bound (i := i) (sig := sig) (method := method.toUInt32)
    ctx.space.bounds ctx.size ctx.effective.inputs.val.length
  change (SerializerInputs.bytes ctx.effective _).length ≤ _ at before
  rw [SerializerInputs.bytes, List.take_length, List.append_assoc] at before
  exact before

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
