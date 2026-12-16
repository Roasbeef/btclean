import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactBody
import BtcLean.Impl.ISA.Spend.SerializerInputs

/-!
  # The effective input count after the SHA write

  Checked claims:
  * For every fresh private stack the caller retains the same working transaction.
  * The live hash records the version and the full number of effective inputs.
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

/-- The serializer uses the original transaction edited by the actual script and method. -/
def WireBody.effective (ctx : WireBody tx i hash sig method ptr q m) : TxBody :=
  LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash sig ctx.size) method.toUInt32

/-- The effective input length equals the measured count, including a
possible restriction to the selected singleton. -/
theorem WireBody.length (ctx : WireBody tx i hash sig method ptr q m) :
    ctx.effective.inputs.val.length = inputCount tx.body method :=
  (inputCount_eq ctx.data.original.valid _).symm

/-- At the first count call the actual caller's live inputs survive
each response, and the stream is the independent prefix at index zero. -/
theorem InputCountAt.transmit (state : InputCountAt tx.body method q t d)
    (ctx : WireBody tx i hash sig method ptr q d.mem) (scratch : Memory) :
    ∃ v, CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
        (btcdAMD64TxEncodeBodyBase + 325) (inputCount tx.body method) d v ∧
      ∃ after : WireBody tx i hash sig method ptr q v.mem,
        WireWriter v.mem (SerializerInputs.bytes after.effective 0) := by
  have version : (Codec.encode tx.body.version).length = 4 := encodeBitVecLE_length _ _
  obtain ⟨v, result⟩ := state.entry.transmit state.writer (by rw [version]; decide) scratch
  have after := ctx.after result.frame (by decide) (result.frame.upper (by decide) (by decide))
  refine ⟨v, result, after, ?_⟩
  rw [SerializerInputs.start, after.length]
  exact result.writer

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
