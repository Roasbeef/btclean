import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactInput
import BtcLean.Impl.ISA.X86.ExecuteSerializerInputsCall
import BtcLean.Impl.ISA.Spend.TxCopyIndexed

/-!
  # The current x86-64 input in the signing transaction

  Checked claims:
  * The effective header selects the measured row at each live index.
  * Its length agrees with the original count write.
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

variable {sp : Word}

/-- The header in the live encoder frame still carries the measured
number of inputs after selection of the active input slice. -/
theorem WireBody.count (ctx : WireBody tx i hash sig method ptr q m) :
    readLE m (signingSP + 72 + 16) 8 = word ctx.effective.inputs.val.length := by
  rw [(ctx.frame.serializerHeader ctx.data.header).length, ctx.length, inputCount]
  split <;> rfl

/-- For each active index, the live table names the actual copied row.
Its five fields encode the corresponding edited input. -/
theorem WireBody.indexed (ctx : WireBody tx i hash sig method ptr q m)
    (active : n < ctx.effective.inputs.val.length) :
    TxCopy.Indexed m (signingSP + 72 + 8) i n tx.body.inputs.val.length ptr
      (LegacyInputs.keyHashScript hash sig ctx.size) method.toUInt32
      ctx.effective.inputs.val[n] :=
  (ctx.frame.serializerArrays ctx.data.arrays).inputs.indexed
    (code := LegacyInputs.keyHashScript hash sig ctx.size) ctx.data.original.valid
    (ctx.frame.serializerHeader ctx.data.header).inputSlice
    (ctx.frame.serializerProgram ctx.data.address ctx.data.limit ctx.data.program) active

/-- Cursor and count lie inside the positive signed range on every
iteration, including the final comparison at equality. -/
theorem WireBody.bounded (ctx : WireBody tx i hash sig method ptr q m) :
    0 < ctx.effective.inputs.val.length ∧ ctx.effective.inputs.val.length ≤ 2 ^ 15 := by
  rw [ctx.length]
  exact inputCount_bounds ctx.data.original.valid ctx.space.bounds

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
