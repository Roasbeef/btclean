import BtcLean.Impl.ISA.X86.EngineWitnessFlagBody
import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactInput
import BtcLean.Impl.ISA.X86.EngineWitnessSigningCountAt
import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamWritten
import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionAt
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockUpdate
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputEnd
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputSent
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputWalk
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWalk

/-!
  # The x86-64 selected transaction serializer

  The counts and row walks follow the vector headers left by the
  checked mode edits. No particular transaction shape is required.

  Checked claims:
  * All selected inputs and outputs reach the byte writer.
  * The lock-time update returns to the encoder with the complete body.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {x g p q : State} {stack : Memory}

/-- The serializer writes the version, both counts, every selected
record and the lock time. All service replies and per-row choices
remain universal. -/
def WireThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (ptr : Word) (q : State) (next : State → Prop) : Prop :=
  let version := Codec.encode tx.body.version
  ∃ d, VersionAt method tx.body.version q d ∧
    ShaWriteRequest (hashAccess permissions) (btcdAMD64TxEncodeBodyBase + 139) [] version d ∧
    ∀ initial, ∃ l c, ShaWriteGrant initial (btcdAMD64TxEncodeBodyBase + 139) [] version d l ∧
      VersionWritten method tx.body.version q l ∧
      InputCountAt tx.body method q l c ∧
      ∀ inputCountStack, ∃ y, CompactUpdate inputCountStack version inputCountSP
          (btcdAMD64TxEncodeBodyBase + 325) (inputCount tx.body method) c y ∧
        ∃ ctx : WireBody tx i hash signature.data method ptr q y.mem,
          WireWriter y.mem (SerializerInputs.bytes ctx.effective 0) ∧
          ∃ a, X86.CheckedTrace (hashAccess permissions) y a ∧
            InputCursor tx i hash signature.data method ptr q 0 a ∧
            ∀ inputs, ∃ b, InputWalk tx i hash signature.data method ptr q inputs 0 a b ∧
              InputsComplete tx i hash signature.data method ptr q b ∧
              ∀ outputCountStack, ∃ e f,
                OutputCountSent tx i hash signature.data method ptr q outputCountStack b e ∧
                X86.CheckedTrace (hashAccess permissions) e f ∧
                OutputCursor tx i hash signature.data method ptr q 0 f ∧
                ∀ outputs, ∃ h, OutputWalk tx i hash signature.data method ptr q outputs 0 f h ∧
                  OutputsComplete tx i hash signature.data method ptr q h ∧
                  ∀ last, ∃ z, BodyUpdate tx i hash signature.data method ptr q last h z ∧
                    BodyReturned tx i hash signature.data method ptr q z ∧ next z

/-- The linked serializer consumes the selected edited body through
its final lock-time write under every permitted writer reply. -/
theorem writeBody {ptr : Word}
    (body : SerializerAt tx i hash signature.data method ptr x g q)
    (space : TxCopy.Buffers permissions tx.body)
    (valid : i < tx.body.inputs.val.length) (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bounds : TxLimits tx.body)
    {next : State → Prop}
    (go : ∀ {z}, BodyReturned tx i hash signature.data method ptr q z → next z) :
    WireThrough tx i hash signature method ptr q next := by
  obtain ⟨d, request⟩ := body.version
  refine ⟨d, request, request.request, ?_⟩
  intro initial
  obtain ⟨l, reply, written⟩ := request.written initial
  obtain ⟨c, count⟩ := written.countAt body valid bounds
  refine ⟨l, c, reply, written, count, ?_⟩
  intro inputCountStack
  have ctx := count.toWire written body size space
  obtain ⟨y, update, after, live⟩ := count.transmit ctx inputCountStack
  obtain ⟨a, start, cursor⟩ := count.beginInputs update after live
  refine ⟨y, update, after, live, a, start, cursor, ?_⟩
  intro inputs
  obtain ⟨b, inputWalk, consumed⟩ := cursor.walk inputs
  refine ⟨b, inputWalk, consumed, ?_⟩
  intro outputCountStack
  obtain ⟨e, sent⟩ := consumed.transmit regular outputCountStack
  obtain ⟨f, step, output⟩ := sent.beginOutputs
  refine ⟨e, f, sent, step, output, ?_⟩
  intro outputs
  obtain ⟨h, outputWalk, complete⟩ := output.walk outputs
  refine ⟨h, outputWalk, complete, ?_⟩
  intro last
  obtain ⟨z, result, done⟩ := complete.transmit body.images last
  exact ⟨z, result, done, go done⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
