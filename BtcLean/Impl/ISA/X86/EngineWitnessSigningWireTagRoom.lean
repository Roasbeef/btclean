import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagWriter

/-!
  # The last x86-64 SHA write fits the receiver

  Checked claims:
  * The original transaction limits bound the method update after the complete body.
  * The actual granted bytes lie outside the receiver and the SHA service frame.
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

variable {sp : Word} {origin : Memory}

/-- The effective vector bound leaves room for lock time and the
four-byte signing method at the end of the preimage. -/
theorem BodyReturned.methodRoom (done : BodyReturned tx i hash sig method ptr q z) :
    (Codec.encode done.ctx.effective).length + (Codec.encode method.toUInt32).length <
      2 ^ 64 := by
  have bound := SerializerOutputs.bound (i := i) (sig := sig) (method := method.toUInt32)
    done.ctx.space.bounds done.ctx.size done.ctx.effective.outputs.val.length
  rw [← SerializerOutputs.complete done.ctx.effective, List.length_append,
    show (Codec.encode done.ctx.effective.lockTime).length = 4 from encodeBitVecLE_length _ _,
    show (Codec.encode method.toUInt32).length = 4 from encodeBitVecLE_length _ _]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right bound 4) 4) (by decide)

/-- The checked method arguments, measured bytes and admitted extents
meet the SHA writer's contract at the original +215 link. -/
theorem TagWriter.request (space : TxCopy.Buffers permissions body)
    (call : TagWriter origin (hashAccess space.outputs.grant) method prior t)
    (fits : prior.length + (Codec.encode method.toUInt32).length < 2 ^ 64) :
    ShaWriteRequest (hashAccess space.outputs.grant) (btcdAMD64BinaryWriteBase + 215)
      prior (Codec.encode method.toUInt32) t := by
  obtain ⟨obj, src, len, cap⟩ := call.args
  refine call.held.data.ready.request space call.pc ?_ call.caller.1 call.caller.2.2.1
    (by decide) (by decide) obj ?_ ?_ ?_ ?_ ?_ call.bytes fits
  · rw [call.caller.1, call.link]
  · rw [src, len]; exact call.held.fresh.1.2.1
  · rw [len, cap]
  · rw [src]; exact .inr (by decide)
  · rw [src, len]; decide
  rw [src, len]; exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
